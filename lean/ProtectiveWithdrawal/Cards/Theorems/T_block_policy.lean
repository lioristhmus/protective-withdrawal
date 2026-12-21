module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Appendices B.1–2 and B.4. A causal roster with enough eligible shifts
in each aligned block admits a causal reservation plan. On legal streams
it staffs each day, matches returns in the following block and controls
the excess of doubles over intervals of source blocks. With marks there is
a personal slot per reader per block. With no marks, at least three workers
and m = 1, any double is unique in its block and uses its owner's first shift. -/
def T_block_policy : Prop :=
  ∀ (k g L m : ℕ) (rate : ℝ) (mark : Bool) (w : PWPolicy k) (low : ℕ → Finset ℕ),
    1 ≤ k → 1 ≤ L → 1 ≤ m → PWCausal w →
    let T := 2 * L * m
    (∀ j : ℕ, low j ⊆ Finset.range T ∧ (low j).card = m ∧
      ∀ u < T, PWDemand rate (j * T + u) ≤ (if u ∈ low j then k else k + 1)) →
    (∀ a, PWLegal g Finset.univ a → ∀ j (i : PWReader k),
      m + (if mark then 2 * k + 1 else 0) ≤ ∑ u ∈ Finset.range T,
        if i ∈ PWActive (w a (j * T + u)) ∧ (2 ≤ k ∨ u ∉ low j) then 1 else 0) →
    ∃ p : PWTaskPolicy k, PWTaskCausal p ∧
      ∀ a r, PWLegal g Finset.univ a → PWLegal L Finset.univ r →
      ∃ z : ℕ → Option (PWReader k),
        let d := p a r
        let G := fun (f : ℕ → ℕ) j => ∑ u ∈ Finset.range T, f (j * T + u)
        (∀ t, (d t).holder = w a t ∧ PWDayOK 2 (PWDemand rate t) (d t) ∧
          ∀ i, (d t).give i = 0 ∧ (d t).own i ≤ 1 ∧
            (d t).first i ≤ (d t).own i + 2 * (if z t = some i then 1 else 0) ∧
            (0 < (d t).first i → i ∈ PWActive (w a t)) ∧
            (z t = some i → i ∈ PWActive (w a t)) ∧
            (t % T ∉ low (t / T) → z t = none → i ∈ PWActive (w a t) → (d t).own i = 1)) ∧
        (∀ i,
              let Z := fun t => if z t = some i then 1 else 0
              let H := fun t => (d t).back i
              let R := PWReturned r i
              G Z 0 = 0 ∧
              (∀ j, G H (j + 1) = G R j ∧ G Z (j + 1) ≤ m) ∧
              (∀ a b, a ≤ b → 2 * (∑ j ∈ Finset.Ico a b, G Z (j + 1)) ≤
                (∑ j ∈ Finset.Ico a b, G R j) + (2 * k + 1 - 1))) ∧
        (mark = true → ∀ i j, 1 ≤ G (fun t => (d t).own i) j) ∧
        (mark = false → 2 ≤ k → m = 1 →
          (∀ j u, u < T → ∀ i, z (j * T + u) = some i →
            ∀ s < u, i ∉ PWActive (w a (j * T + s))) ∧
          (∀ j, G (fun t => if z t ≠ none then 1 else 0) j ≤ 1))

end ProtectiveWithdrawal.Cards
