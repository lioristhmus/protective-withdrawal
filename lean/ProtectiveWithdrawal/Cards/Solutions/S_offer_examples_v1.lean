module

public import ProtectiveWithdrawal.Cards.Theorems.T_offer_examples
public import ProtectiveWithdrawal.Cards.Theorems.T_whole_policy
public import ProtectiveWithdrawal.Cards.Theorems.T_two_offers
public import ProtectiveWithdrawal.Cards.Theorems.T_offer_tools
public import ProtectiveWithdrawal.Cards.Theorems.T_width
public import ProtectiveWithdrawal.Cards.Theorems.T_bands
import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma leastThree (mode : PWOfferMode)
    (test : ∀ H : ℕ, PWDelayOK 7 2 3 mode false (9 / 10) H ↔
      24 * (9 / 10 : ℝ) ^ H ≤ 18) :
    IsLeast {H | PWDelayOK 7 2 3 mode false (9 / 10) H} 3 := by
  refine ⟨(test 3).mpr (by norm_num), ?_⟩
  intro H h
  have cost := (test H).mp h
  by_contra hlt
  have casesH : H = 0 ∨ H = 1 ∨ H = 2 := by omega
  rcases casesH with rfl | rfl | rfl <;> norm_num at cost

private lemma singletonBands (bands : T_bands) (k a r : ℕ)
    (hk : 1 ≤ k) (ha : 2 ≤ a) (hr : 3 ≤ r) (ho : r % 2 = 1)
    (hn : 2 * k + 1 = r * (2 * a + 1)) (hw : PWWidth r ≤ a) :
    ∃ S : Finset (PWReader k), S ⊆ PWNames k a ∧ PWMinimalList a S ∧ S.card = PWWidth r := by
  obtain ⟨G, card, disj, report, test⟩ :=
    bands k a r hk ha hr ho hn (fun _ => 1) (fun _ => Nat.one_pos) (by simpa using hw)
  let S := Finset.univ.biUnion G
  refine ⟨S, report.1, ⟨?_, ?_⟩, ?_⟩
  · apply (test S (Finset.Subset.refl _)).mpr
    intro i
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (G i).card by rw [card]; exact Nat.one_pos)
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩, hx⟩⟩
  · intro x hx success
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y, hy⟩ := (test (S.erase x) (Finset.erase_subset _ _)).mp success i
    obtain ⟨hyx, hyi⟩ := Finset.mem_inter.mp hy
    exact (Finset.mem_erase.mp hyx).1 (Finset.card_le_one_iff.mp (card i).le hyi hi)
  · calc
      S.card = ∑ i, (G i).card := by
        apply Finset.card_biUnion
        exact fun i _ j _ hij => disj i j hij
      _ = PWWidth r := by simp [card]

/-- Evaluate the product for two departments and test the first four
deadlines exactly. For the two list sizes use a minimal sublist of a
single department and the union of disjoint singleton groups. -/
theorem S_offer_examples_v1 (whole : T_whole_policy) (two : T_two_offers)
    (tools : T_offer_tools) (width : T_width) (bands : T_bands) : T_offer_examples := by
  have test (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) (H : ℕ) :
      (PWDelayOK 7 2 3 PWOfferMode.whole false δ H ↔ 24 * δ ^ H ≤ 18) ∧
      (PWDelayOK 7 2 3 PWOfferMode.individual false δ H ↔ 24 * δ ^ H ≤ 18) := by
    obtain ⟨hw, hi⟩ := whole 7 2 3 δ H (by decide) le_rfl le_rfl rfl rfl hd hd1
    have prod : (∏ s ∈ Finset.Icc 2 (2 : ℕ), (1 - 1 / (2 * (s : ℝ)))) = 3 / 4 := by
      norm_num [Finset.Icc_self]
    rw [prod] at hw hi
    have scale : δ ^ H ≤ 3 / 4 ↔ 24 * δ ^ H ≤ 18 := by
      rw [show (3 / 4 : ℝ) = 18 / 24 by norm_num, le_div_iff₀ (by norm_num), mul_comm]
    exact ⟨hw.trans scale, Iff.trans ⟨hi false,
      two 7 3 δ H (by decide) le_rfl rfl rfl hd hd1⟩ scale⟩
  have h := test (9 / 10) (by norm_num) (by norm_num)
  refine ⟨test, leastThree _ (fun H => (h H).1), leastThree _ (fun H => (h H).2), ?_⟩
  intro k a r hk ha hr ho hn sizes
  obtain ⟨_, _, minimize, bound, dept⟩ := tools k a r hk ha hr ho hn
  constructor
  · constructor
    · let j : Fin a := ⟨0, by omega⟩
      obtain ⟨legal, success⟩ := dept j
      obtain ⟨S, sub, minimal⟩ := minimize _ success
      have names := Finset.Subset.trans sub legal
      obtain ⟨_, charge, lower⟩ := bound S names
      have upper := charge j
      rw [PWCharge, Finset.inter_eq_left.mpr sub] at upper
      exact ⟨S, names, minimal, le_antisymm upper (lower minimal.1)⟩
    · rintro _ ⟨S, names, minimal, rfl⟩
      exact (bound S names).2.2 minimal.1
  · intro hw
    refine ⟨singletonBands bands k a r hk ha hr ho hn hw, ?_⟩
    rintro _ ⟨S, _, minimal, rfl⟩
    exact (width k a r hk ha hr ho hn S minimal).1

end ProtectiveWithdrawal.Cards
