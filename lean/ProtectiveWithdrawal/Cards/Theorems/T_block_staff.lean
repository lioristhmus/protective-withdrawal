module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- One block in B.1–2 and B.4. Given low dates, daily intake and two
return quotas per reader, fix a causal choice of reservations and double
owners. On rosters with enough eligible shifts it meets all quotas and
daily bounds. Marking guarantees a personal slot per reader. With at least
three workers, no marks and at most one double, this double uses its
owner's first shift. -/
def T_block_staff : Prop :=
  ∀ (k T : ℕ), 1 ≤ k →
    ∀ (q : ℕ → ℕ) (low : Finset ℕ) (l b : PWReader k → ℕ) (mark : Bool),
      low ⊆ Finset.range T → (∑ i, l i) ≤ low.card →
      (∀ u < T, q u ≤ if u ∈ low then k else k + 1) →
      ∃ p : (ℕ → PWReader k) → ℕ → PWDay k × Option (PWReader k),
        (∀ e e' u, (∀ s ≤ u, e s = e' s) → p e u = p e' u) ∧
        ∀ e, (∀ i : PWReader k, (∑ j, b j) + (if mark then 2 * k + 1 else 0) ≤
          ∑ u ∈ Finset.range T,
            if i ∈ PWActive (e u) ∧ (2 ≤ k ∨ u ∉ low) then 1 else 0) →
          let d := fun u => (p e u).1
          let z := fun u => (p e u).2
          (∀ u < T, (d u).holder = e u ∧ PWDayOK 2 (q u) (d u) ∧
            ∀ i, (d u).give i = 0 ∧ (d u).own i ≤ 1 ∧
              (d u).first i ≤ (d u).own i + 2 * (if z u = some i then 1 else 0) ∧
              (0 < (d u).first i → i ∈ PWActive (e u)) ∧
              (z u = some i → i ∈ PWActive (e u)) ∧
              (u ∉ low → z u = none → i ∈ PWActive (e u) → (d u).own i = 1)) ∧
          (∀ i, (∑ u ∈ Finset.range T, if z u = some i then 1 else 0) = b i ∧
            (∑ u ∈ Finset.range T, (d u).back i) = l i + b i ∧
            (mark = true → 1 ≤ ∑ u ∈ Finset.range T, (d u).own i)) ∧
          (mark = false → 2 ≤ k → (∑ i, b i) ≤ 1 →
            ∀ u < T, ∀ i, z u = some i → ∀ s < u, i ∉ PWActive (e s))

end ProtectiveWithdrawal.Cards
