module

public import ProtectiveWithdrawal.Cards.Theorems.T_block_weight
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace ProtectiveWithdrawal.Cards

open Polynomial

/-- Group the letters by weight and expand the power over all words.
For existence, put the weight-one letter in any s positions. -/
theorem S_block_weight_v1 : T_block_weight := by
  unfold T_block_weight
  intro α inst w a b hw hb r s
  constructor
  · have hm : ∀ x ∈ Finset.univ, w x ∈ Finset.range (a + 1) :=
      fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hw x))
    have hp : (∑ t ∈ Finset.range (a + 1), C (b t) * X ^ t : Polynomial ℕ) =
        ∑ x : α, X ^ w x := by
      rw [← Finset.sum_fiberwise_of_maps_to' hm (fun t => (X : Polynomial ℕ) ^ t)]
      refine Finset.sum_congr rfl ?_
      intro t _
      rw [Finset.sum_const, nsmul_eq_mul, ← hb t, Nat.card_eq_fintype_card,
        Fintype.card_subtype, ← C_eq_natCast, Nat.cast_id]
    rw [hp, Fintype.sum_pow]
    simp only [Finset.prod_pow_eq_pow_sum, finsetSum_coeff, coeff_X_pow,
      Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := s),
      Finset.sum_boole, Nat.cast_id]
  · intro h0 h1 hs
    rw [← hb] at h0 h1
    obtain ⟨x, hx⟩ := (Nat.card_pos_iff.mp h0).1.some
    obtain ⟨y, hy⟩ := (Nat.card_pos_iff.mp h1).1.some
    obtain ⟨u, _, hu⟩ := Finset.exists_subset_card_eq
      (show s ≤ (Finset.univ : Finset (Fin r)).card by simpa using hs)
    refine Nat.card_pos_iff.mpr ⟨⟨⟨fun j => if j ∈ u then y else x, ?_⟩⟩, inferInstance⟩
    simp [apply_ite w, hy, hx, hu]

end ProtectiveWithdrawal.Cards
