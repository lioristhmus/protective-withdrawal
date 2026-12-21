module

public import ProtectiveWithdrawal.Cards.Definitions.D_schedule_v1

@[expose] public section

namespace ProtectiveWithdrawal.Cards

/-- Daily shifts for Appendices B.1, B.2 and B.4. A low date can have
an idle reservation or a named return. A mark protects one normal shift
and a double instead routes its owner's return to a colleague. With only
two workers neither change is requested on a low date. The first readings
can be reduced to any demand within the nominal daily intake. -/
def T_day_layout : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (e : PWReader k) (low : Option (Option (PWReader k)))
      (mark dbl : Option (PWReader k)) (q : ℕ),
    (PWActive e).card = k + 1 →
    (mark = none ∨ dbl = none) →
    (∀ i, mark = some i → i ∈ PWActive e) →
    (∀ i, dbl = some i → i ∈ PWActive e) →
    (k = 1 → low ≠ none → mark = none ∧ dbl = none) →
    q ≤ (if low = none then k + 1 else k) →
    ∃ d : PWDay k, d.holder = e ∧ PWDayOK 2 q d ∧
      ∀ i, d.give i = 0 ∧
        d.back i = (if low = some (some i) then 1 else 0) +
          (if dbl = some i then 1 else 0) ∧
        d.own i ≤ 1 ∧
        (mark = some i → d.own i = 1) ∧
        (low = none → dbl = none → i ∈ PWActive e → d.own i = 1) ∧
        d.first i ≤ d.own i + 2 * (if dbl = some i then 1 else 0) ∧
        (0 < d.first i → i ∈ PWActive e)

end ProtectiveWithdrawal.Cards
