module

public import ProtectiveWithdrawal.Cards.Theorems.T_cut_window
public import ProtectiveWithdrawal.Cards.Theorems.T_parity_window

@[expose] public section

namespace ProtectiveWithdrawal.Cards

-- Coordinates are measured from the first block start, including in the prefix.
private def tripleAt (a u : ℕ) (V : ℕ → Prop) : Prop :=
  ∃ x y z : ℕ, u ≤ x ∧ x < y ∧ y < z ∧ z < u + (2 * a + 1) ∧
    x % 2 ≠ y % 2 ∧ y % 2 ≠ z % 2 ∧ V x ∧ V y ∧ V z

private def cutPairs (a u : ℕ) (V : ℕ → Prop) : Prop :=
  (∃ e o : Fin a, V (2 * e.val) ∧ V (2 * o.val + 1) ∧ u ≤ 2 * e.val ∧ e ≤ o) ∨
  (∃ e o : Fin a, V (2 * a + 1 + 2 * e.val) ∧ V (2 * a + 1 + (2 * o.val + 1)) ∧
    e ≤ o ∧ 2 * o.val + 1 < u) ∨
  ((∃ o : Fin a, V (2 * o.val + 1) ∧ u ≤ 2 * o.val + 1) ∧
    (∃ e : Fin a, V (2 * a + 1 + 2 * e.val) ∧ 2 * e.val < u))

private lemma suffixPair {a u x y : ℕ} {V : ℕ → Prop} (hx : V x) (hy : V y)
    (hux : u ≤ x) (hxy : x < y) (hya : y < 2 * a)
    (px : x % 2 = 0) (py : y % 2 = 1) : cutPairs a u V := by
  refine Or.inl ⟨⟨x / 2, by omega⟩, ⟨y / 2, by omega⟩, ?_, ?_, ?_, ?_⟩
  · exact (show 2 * (x / 2) = x by omega).symm ▸ hx
  · exact (show 2 * (y / 2) + 1 = y by omega).symm ▸ hy
  · change u ≤ 2 * (x / 2)
    omega
  · change x / 2 ≤ y / 2
    omega

private lemma prefixPair {a u x y : ℕ} {V : ℕ → Prop} (hx : V x) (hy : V y)
    (hu : u < 2 * a + 1) (hax : 2 * a < x) (hxy : x < y) (hyu : y < u + (2 * a + 1))
    (px : x % 2 = 1) (py : y % 2 = 0) : cutPairs a u V := by
  let i := (x - (2 * a + 1)) / 2
  let j := (y - (2 * a + 1)) / 2
  have hi : 2 * a + 1 + 2 * i = x := by omega
  have hj : 2 * a + 1 + (2 * j + 1) = y := by omega
  refine Or.inr (Or.inl ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ?_, ?_, ?_, ?_⟩)
  · exact hi.symm ▸ hx
  · exact hj.symm ▸ hy
  · change i ≤ j
    omega
  · change 2 * j + 1 < u
    omega

private lemma crossingPair {a u x z : ℕ} {V : ℕ → Prop} (hx : V x) (hz : V z)
    (hux : u ≤ x) (hxa : x < 2 * a) (haz : 2 * a < z)
    (hzu : z < u + (2 * a + 1)) (px : x % 2 = 1) (pz : z % 2 = 1) :
    cutPairs a u V := by
  let i := x / 2
  let j := (z - (2 * a + 1)) / 2
  have hi : 2 * i + 1 = x := by omega
  have hj : 2 * a + 1 + 2 * j = z := by omega
  refine Or.inr (Or.inr ⟨⟨⟨i, by omega⟩, ?_, ?_⟩, ⟨⟨j, by omega⟩, ?_, ?_⟩⟩)
  · exact hi.symm ▸ hx
  · change u ≤ 2 * i + 1
    omega
  · exact hj.symm ▸ hz
  · change 2 * j < u
    omega

-- If the triple begins even, the middle point is odd. Otherwise both
-- endpoints are odd. The odd points cannot coincide with the fixed one.
private lemma classifyTriple {a u : ℕ} {V : ℕ → Prop}
    (hu : u < 2 * a + 1) (hfix : V (2 * a)) : tripleAt a u V ↔ cutPairs a u V := by
  constructor
  · rintro ⟨x, y, z, hux, hxy, hyz, hzu, pxy, pyz, hx, hy, hz⟩
    by_cases px : x % 2 = 0
    · by_cases hya : y < 2 * a
      · exact suffixPair hx hy hux hxy hya px (by omega)
      · exact prefixPair hy hz hu (by omega) hyz hzu (by omega) (by omega)
    · by_cases hax : 2 * a < x
      · exact prefixPair hx hy hu hax hxy (by omega) (by omega) (by omega)
      · by_cases hza : z < 2 * a
        · exact suffixPair hy hz (by omega) hyz hza (by omega) (by omega)
        · exact crossingPair hx hz hux (by omega) (by omega) hzu (by omega) (by omega)
  · rintro (⟨e, o, he, ho, hue, heo⟩ | ⟨e, o, he, ho, heo, hou⟩ | ⟨⟨o, ho, huo⟩, ⟨e, he, heu⟩⟩)
    · refine ⟨2 * e.val, 2 * o.val + 1, 2 * a, hue, ?_, ?_, ?_, ?_, ?_, he, ho, hfix⟩ <;> omega
    · refine ⟨2 * a, 2 * a + 1 + 2 * e.val, 2 * a + 1 + (2 * o.val + 1),
        ?_, ?_, ?_, ?_, ?_, ?_, hfix, he, ho⟩ <;> omega
    · refine ⟨2 * o.val + 1, 2 * a, 2 * a + 1 + 2 * e.val,
        huo, ?_, ?_, ?_, ?_, ?_, ho, hfix, he⟩ <;> omega

variable {k a r : ℕ}

private lemma allStarts {g : ℕ} {S : Finset (PWReader k)} (hn : 2 * k + 1 = r * g)
    (hg : 0 < g) :
    PWPoolWindow g S ↔ ∀ (t : Fin r) (u : ℕ), u < g →
      PWPoolCount 1 (PWWinSet S g (t.val * g + u)) := by
  constructor
  · intro w t u _ i
    let s := t.val * g + u
    obtain ⟨d, hd, auth⟩ := w i s
    change PWAt k (s + d) ∈ PWAuth S i at auth
    obtain ⟨mem, dist⟩ := Finset.mem_filter.mp auth
    apply Finset.one_le_card.mpr
    exact ⟨PWAt k (s + d), Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨mem, Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, rfl⟩⟩, dist⟩⟩
  · intro h i s
    let b := s % (2 * k + 1)
    have hb : b < r * g := hn ▸ (show b < 2 * k + 1 from Nat.mod_lt _ (Nat.succ_pos _))
    let t : Fin r := ⟨b / g, (Nat.div_lt_iff_lt_mul hg).mpr hb⟩
    have start : t.val * g + b % g = b := by
      change b / g * g + b % g = b
      rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    have hc := h t (b % g) (Nat.mod_lt _ hg) i
    rw [start] at hc
    obtain ⟨e, he⟩ := Finset.one_le_card.mp hc
    obtain ⟨win, dist⟩ := Finset.mem_filter.mp he
    obtain ⟨mem, offsets⟩ := Finset.mem_inter.mp win
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp offsets
    have heq : PWAt k (b + d) = PWAt k (s + d) := Fin.ext (Nat.mod_add_mod _ _ _)
    refine ⟨d, Finset.mem_range.mp hd, ?_⟩
    change PWAt k (s + d) ∈ PWAuth S i
    rw [← heq]
    exact Finset.mem_filter.mpr ⟨mem, dist⟩

private lemma shiftTriple (parity : T_parity_window) (hk : 1 ≤ k)
    (hg : 2 * a + 1 ≤ 2 * k + 1) (S : Finset (PWReader k)) (b u : ℕ) :
    PWPoolCount 1 (PWWinSet S (2 * a + 1) (b + u)) ↔
      tripleAt a u (fun i => PWAt k (b + i) ∈ S) := by
  rw [parity k _ hk hg S (b + u)]
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hz, pxy, pyz, hx, hy, hz'⟩
    rw [Nat.add_assoc] at hx hy hz'
    refine ⟨u + x, u + y, u + z, ?_, ?_, ?_, ?_, ?_, ?_, hx, hy, hz'⟩ <;> omega
  · rintro ⟨x, y, z, hux, hxy, hyz, hz, pxy, pyz, hx, hy, hz'⟩
    refine ⟨x - u, y - u, z - u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rwa [Nat.add_assoc, Nat.add_sub_of_le hux]
    · rwa [Nat.add_assoc, Nat.add_sub_of_le (show u ≤ y by omega)]
    · rwa [Nat.add_assoc, Nat.add_sub_of_le (show u ≤ z by omega)]

private lemma blockResidue (hn : 2 * k + 1 = r * (2 * a + 1)) (t : Fin r)
    {x : ℕ} (hx : x < 2 * a + 1) :
    PWAt k (t.val * (2 * a + 1) + x) ∈ PWOutside k a ↔ x = 2 * a := by
  have hd : 2 * a + 1 ∣ 2 * k + 1 := ⟨r, hn.trans (Nat.mul_comm _ _)⟩
  simp only [PWOutside, Finset.mem_filter, Finset.mem_univ, true_and, PWAt]
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_comm (t.val * _), Nat.mul_comm t.val,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private lemma nextBase {g : ℕ} (hn : 2 * k + 1 = r * g) (t : Fin r) (x : ℕ) :
    PWAt k (t.val * g + (g + x)) = PWAt k ((PWNext t).val * g + x) := by
  rw [← Nat.add_assoc, ← Nat.succ_mul]
  change PWAt k ((t.val + 1) * g + x) = PWAt k ((t.val + 1) % r * g + x)
  by_cases h : t.val + 1 < r
  · rw [Nat.mod_eq_of_lt h]
  · rw [show t.val + 1 = r by omega, Nat.mod_self, Nat.zero_mul, Nat.zero_add, ← hn,
      Nat.add_comm (2 * k + 1)]
    exact Fin.ext (Nat.add_mod_right _ _)

private lemma slotTest (hn : 2 * k + 1 = r * (2 * a + 1)) (A : Finset (PWReader k))
    (t : Fin r) (j : Fin a) (p : ℕ) (hp : p < 2) :
    PWAt k (t.val * (2 * a + 1) + (2 * j.val + p)) ∈ PWOutside k a ∪ A ↔
      PWSlot k a t.val j.val p ∈ A := by
  rw [Finset.mem_union, blockResidue hn t (by omega), or_iff_right (by omega),
    PWSlot, Nat.add_assoc]

-- Pass from arbitrary starts to block cuts. Identify each available
-- nonfixed position with the corresponding offer, wrapping the block
-- number only after the parity comparison has been made.
theorem S_cut_window_v1 (parity : T_parity_window) : T_cut_window := by
  intro k a r hk _ha hr _hodd hn A
  let g := 2 * a + 1
  let S := PWOutside k a ∪ A
  have hg : g ≤ 2 * k + 1 := hn.symm ▸ Nat.le_mul_of_pos_left g (show 0 < r by omega)
  change PWPoolWindow g S ↔ _
  rw [allStarts hn (Nat.succ_pos _)]
  refine forall_congr' fun t => forall_congr' fun u => forall_congr' fun hu => ?_
  let V := fun x => PWAt k (t.val * g + x) ∈ S
  have hfix : V (2 * a) :=
    Finset.mem_union.mpr (Or.inl ((blockResidue hn t (Nat.lt_succ_self _)).mpr rfl))
  have leftEven (j : Fin a) : V (2 * j.val) ↔ PWSlot k a t.val j.val 0 ∈ A :=
    slotTest hn A t j 0 (by omega)
  have leftOdd (j : Fin a) : V (2 * j.val + 1) ↔ PWSlot k a t.val j.val 1 ∈ A :=
    slotTest hn A t j 1 (by omega)
  have rightEven (j : Fin a) : V (2 * a + 1 + 2 * j.val) ↔
      PWSlot k a (PWNext t).val j.val 0 ∈ A := by
    unfold V
    rw [nextBase hn]
    exact slotTest hn A (PWNext t) j 0 (by omega)
  have rightOdd (j : Fin a) : V (2 * a + 1 + (2 * j.val + 1)) ↔
      PWSlot k a (PWNext t).val j.val 1 ∈ A := by
    unfold V
    rw [nextBase hn]
    exact slotTest hn A (PWNext t) j 1 (by omega)
  refine (shiftTriple parity hk hg S (t.val * g) u).trans ((classifyTriple hu hfix).trans ?_)
  simp only [cutPairs, leftEven, leftOdd, rightEven, rightOdd]

end ProtectiveWithdrawal.Cards
