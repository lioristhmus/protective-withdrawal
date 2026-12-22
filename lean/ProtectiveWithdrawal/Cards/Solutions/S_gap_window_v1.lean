module

public import ProtectiveWithdrawal.Cards.Theorems.T_gap_window
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private lemma fullTurn {k : ℕ} (t : ℕ) :
    PWAt k (t + (2 * k + 1)) = PWAt k t :=
  Fin.ext (Nat.add_mod_right _ _)

/-- From any selected position there is a first positive return within
one turn, even when the starting name is the only name. -/
private lemma nextReturn {k t : ℕ} {S : Finset (PWReader k)} (ht : PWAt k t ∈ S) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 * k + 1 ∧ PWAt k (t + d) ∈ S ∧
      ∀ j : ℕ, 0 < j → j < d → PWAt k (t + j) ∉ S := by
  have ht' : PWAt k (t + (2 * k + 1)) ∈ S := by rwa [fullTurn]
  have hex : ∃ d : ℕ, 0 < d ∧ PWAt k (t + d) ∈ S :=
    ⟨2 * k + 1, Nat.succ_pos _, ht'⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨Nat.succ_pos _, ht'⟩,
    (Nat.find_spec hex).2, fun _ hj hlt hm => Nat.find_min hex hlt ⟨hj, hm⟩⟩

/-- Shift a window by one place. If the witness leaves the window,
replace it by the next selected position. -/
private lemma shiftHit {k g : ℕ} {S : Finset (PWReader k)}
    (next : ∀ u, PWAt k u ∈ S → ∃ d : ℕ, 0 < d ∧ d ≤ g ∧ PWAt k (u + d) ∈ S)
    {u : ℕ} (hit : ∃ d : ℕ, d < g ∧ PWAt k (u + d) ∈ S) :
    ∃ d : ℕ, d < g ∧ PWAt k (u + 1 + d) ∈ S := by
  obtain ⟨d, hd, hm⟩ := hit
  cases d with
  | zero =>
    obtain ⟨e, he, heg, he'⟩ := next u hm
    refine ⟨e - 1, by omega, ?_⟩
    rwa [show u + 1 + (e - 1) = u + e by omega]
  | succ d =>
    refine ⟨d, by omega, ?_⟩
    rwa [show u + 1 + d = u + d.succ by omega]

/-- Read the first hit in a window immediately after a gap's start.
For the converse, shift a known hit until the desired start is reached
one full turn later. -/
theorem S_gap_window_v1 : T_gap_window := by
  classical
  unfold T_gap_window
  intro k gap largest
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g A
    constructor
    · intro h i
      obtain ⟨t, _, ht⟩ := h i 0
      obtain ⟨d, hd, hn, hm, hfirst⟩ := nextReturn (t := 0 + t) (S := A i) ht
      have hg : gap (A i) d := ⟨hd, hn, 0 + t, ht, hm, hfirst⟩
      let l := Nat.findGreatest (gap (A i)) (2 * k + 1)
      have hl : gap (A i) l := Nat.findGreatest_spec hn hg
      refine ⟨l, ⟨hl, fun _ he => Nat.le_findGreatest he.2.1 he⟩, ?_⟩
      obtain ⟨_, _, u, _, _, first⟩ := hl
      obtain ⟨j, hj, hjm⟩ := h i (u + 1)
      by_contra hgt
      apply first (1 + j) (by omega) (by omega)
      rw [← Nat.add_assoc]
      exact hjm
    · intro h i t
      obtain ⟨l, ⟨hl, bound⟩, hlg⟩ := h i
      have next (u : ℕ) (hu : PWAt k u ∈ A i) :
          ∃ d : ℕ, 0 < d ∧ d ≤ g ∧ PWAt k (u + d) ∈ A i := by
        obtain ⟨d, hd, hn, hm, hf⟩ := nextReturn hu
        exact ⟨d, hd, (bound d ⟨hd, hn, u, hu, hm, hf⟩).trans hlg, hm⟩
      obtain ⟨hpos, _, u, hu, _, _⟩ := hl
      let x := PWAt k u
      have hx : PWAt k x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
      have walk (b : ℕ) : ∃ d : ℕ, d < g ∧ PWAt k (x.val + b + d) ∈ A i := by
        induction b with
        | zero => exact ⟨0, by omega, by change PWAt k x.val ∈ A i; rw [hx]; exact hu⟩
        | succ b ih => exact shiftHit next (u := x.val + b) ih
      obtain ⟨d, hd, hm⟩ := walk (t + (2 * k + 1) - x.val)
      have hxlt := x.isLt
      rw [show x.val + (t + (2 * k + 1) - x.val) + d = t + d + (2 * k + 1) by omega,
        fullTurn] at hm
      exact ⟨d, hd, hm⟩
  · rintro ⟨_, ⟨_, _, u, hu, _⟩, _⟩
    exact Finset.notMem_empty _ hu
  · intro x l
    have hturn : gap {x} (2 * k + 1) := by
      have hx : PWAt k x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
      refine ⟨Nat.succ_pos _, le_rfl, x.val, Finset.mem_singleton.mpr hx,
        Finset.mem_singleton.mpr ((fullTurn _).trans hx), ?_⟩
      intro j hj hlt hm
      have he := (Finset.mem_singleton.mp hm).trans hx.symm
      have hmod : x.val + j ≡ x.val + 0 [MOD 2 * k + 1] := congrArg Fin.val he
      have hzero : j % (2 * k + 1) = 0 % (2 * k + 1) := Nat.ModEq.add_left_cancel' _ hmod
      rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at hzero
      omega
    constructor
    · intro h
      exact le_antisymm h.1.2.1 (h.2 _ hturn)
    · rintro rfl
      exact ⟨hturn, fun _ h => h.2.1⟩
  · intro A h
    obtain ⟨d, hd, _⟩ := h (PWAt k 0) 0
    exact Nat.not_lt_zero d hd

end ProtectiveWithdrawal.Cards
