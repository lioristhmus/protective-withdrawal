module

public import ProtectiveWithdrawal.Cards.Theorems.T_bands
public import ProtectiveWithdrawal.Cards.Theorems.T_coherence
public import ProtectiveWithdrawal.Cards.Theorems.T_plan_count
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k a r n : ℕ}

-- Split the first sum b departments into consecutive intervals.
private def ordered (D : Fin n → Finset (Fin a)) : Prop :=
  ∀ i j, i < j → ∀ x ∈ D i, ∀ y ∈ D j, x < y

private lemma intervals (b : Fin n → ℕ) (hs : (∑ i, b i) ≤ a) :
    ∃ D : Fin n → Finset (Fin a), (∀ i, (D i).card = b i) ∧ ordered D := by
  let below (i : Fin n) := Finset.univ.filter fun j => j < i
  let base (i : Fin n) := ∑ j ∈ below i, b j
  have bound (i : Fin n) (s : Finset (Fin n)) (h : insert i (below i) ⊆ s) :
      base i + b i ≤ ∑ j ∈ s, b j := by
    have hsum : ∑ j ∈ insert i (below i), b j ≤ ∑ j ∈ s, b j :=
      Finset.sum_le_sum_of_subset h
    rw [Finset.sum_insert (by simp [below]), Nat.add_comm] at hsum
    exact hsum
  have endLe (i : Fin n) : base i + b i ≤ a :=
    (bound i _ (Finset.subset_univ _)).trans hs
  let dep (i : Fin n) (x : Fin (b i)) : Fin a :=
    ⟨base i + x.val, lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) (endLe i)⟩
  refine ⟨fun i => Finset.univ.image (dep i), ?_, ?_⟩
  · intro i
    have hinj : Function.Injective (dep i) := by
      intro x y h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro i j hij x hx y hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    have h : base i + b i ≤ base j := by
      apply bound
      intro l hl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hh
      · exact hij
      · exact lt_trans (Finset.mem_filter.mp hh).2 hij
    change base i + u.val < base j + v.val
    omega

private lemma indexLe {D : Fin n → Finset (Fin a)} (ho : ordered D)
    {i j : Fin n} {x y : Fin a} (hx : x ∈ D i) (hy : y ∈ D j) (h : x ≤ y) : i ≤ j :=
  le_of_not_gt fun hji => (not_lt_of_ge h) (ho j i hji y hy x hx)

private lemma uniqueIndex {D : Fin n → Finset (Fin a)} (ho : ordered D)
    {i j : Fin n} {x : Fin a} (hx : x ∈ D i) (hy : x ∈ D j) : i = j :=
  le_antisymm (indexLe ho hx hy le_rfl) (indexLe ho hy hx le_rfl)

-- Group numbers, starting at zero: interleaved P,L in positive blocks,
-- the two groups in block zero, then all positive U and all positive Q.
private def band (t : Fin r) (p : Fin 4) : Fin (PWWidth r) :=
  ⟨if t.val = 0 then 2 * r - 2 + p.val % 2
    else if p.val < 2 then 2 * t.val - 2 + p.val
    else if p.val = 2 then 2 * r - 1 + t.val else 3 * r - 2 + t.val,
    by unfold PWWidth; split_ifs <;> omega⟩

private lemma sameBand {t u : Fin r} {p q : Fin 4} (h : band t p = band u q) :
    t = u ∧ p.val % 2 = q.val % 2 := by
  have e := congrArg Fin.val h
  simp only [band] at e
  split_ifs at e <;> omega

private lemma allBands (hr : 3 ≤ r) (i : Fin (PWWidth r)) :
    ∃ (t : Fin r) (p : Fin 4), band t p = i := by
  have hi := i.isLt
  unfold PWWidth at hi
  by_cases h : i.val < 2 * r - 2
  · let t : Fin r := ⟨i.val / 2 + 1, by omega⟩
    let p : Fin 4 := ⟨i.val % 2, by omega⟩
    refine ⟨t, p, Fin.ext ?_⟩
    simp only [band, t, p]
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left (Nat.mod_lt _ (by decide : 0 < 2))]
    omega
  by_cases h' : i.val < 2 * r
  · let p : Fin 4 := ⟨i.val - (2 * r - 2), by omega⟩
    refine ⟨⟨0, by omega⟩, p, Fin.ext ?_⟩
    simp only [band, p, ite_true]
    omega
  by_cases h'' : i.val < 3 * r - 1
  · refine ⟨⟨i.val - (2 * r - 1), by omega⟩, 2, Fin.ext ?_⟩
    simp [band]
    split <;> omega
  · refine ⟨⟨i.val - (3 * r - 2), by omega⟩, 3, Fin.ext ?_⟩
    simp [band]
    split <;> omega

private lemma withinBand (t : Fin r) :
    band t 0 ≤ band t 2 ∧ band t 1 ≤ band t 3 ∧
    band t 0 ≤ band t 1 ∧ band t 2 ≤ band t 3 ∧
    (t.val = 0 → band t 0 = band t 2 ∧ band t 1 = band t 3) ∧
    (t.val ≠ 0 → band t 1 < band t 2) := by
  by_cases h : t.val = 0 <;> simp [band, h]
  omega

private lemma acrossBand (t : Fin r) :
    band (PWNext t) 0 ≤ band t 2 ∧ band (PWNext t) 1 ≤ band t 3 ∧
    (t.val ≠ 0 → band t 0 < band (PWNext t) 0) ∧
    ((PWNext t).val ≠ 0 → band t 3 < band (PWNext t) 3) := by
  have hnext : (PWNext t).val = if t.val + 1 < r then t.val + 1 else 0 := by
    change (t.val + 1) % r = _
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show t.val + 1 = r by omega, Nat.mod_self]
  by_cases h : t.val = 0 <;> by_cases g : (PWNext t).val = 0 <;>
    simp [band, h, g] <;> split_ifs at hnext <;> omega

private lemma bandCoherent (r : ℕ) :
    PWCoherent (a := PWWidth r) (r := r) (fun u => band u.1 u.2) := by
  intro t
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := withinBand t
  obtain ⟨h₅, h₆, _⟩ := acrossBand t
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

-- Every coherent plan in group numbers, using the specified block and
-- parity for each name, must use precisely the prescribed groups.
private lemma forced (d : PWPlan (PWWidth r) r) (hc : PWCoherent d)
    (hd : ∀ t p, ∃ q : Fin 4, q.val % 2 = p.val % 2 ∧ d (t, p) = band t q) :
    ∀ t p, d (t, p) = band t p := by
  have even (t : Fin r) (p : Fin 4) (hp : p.val % 2 = 0) :
      d (t, p) = band t 0 ∨ d (t, p) = band t 2 := by
    obtain ⟨q, hq, h⟩ := hd t p
    rcases (show q = 0 ∨ q = 2 by omega) with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  have odd (t : Fin r) (p : Fin 4) (hp : p.val % 2 = 1) :
      d (t, p) = band t 1 ∨ d (t, p) = band t 3 := by
    obtain ⟨q, hq, h⟩ := hd t p
    rcases (show q = 1 ∨ q = 3 by omega) with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  have minP (t : Fin r) : band t 0 ≤ d (t, 0) := by
    have := (withinBand t).1
    rcases even t 0 (by decide) with h | h <;> rw [h]
    omega
  have maxQ (t : Fin r) : d (t, 3) ≤ band t 3 := by
    have := (withinBand t).2.1
    rcases odd t 3 (by decide) with h | h <;> rw [h]
    omega
  intro t p
  obtain ⟨_, _, hpl, huq, hnext, _⟩ := hc t
  have hP := even t 0 (by decide)
  have hL := odd t 1 (by decide)
  have hU := even t 2 (by decide)
  have hQ := odd t 3 (by decide)
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  by_cases h : t.val = 0
  · obtain ⟨he, ho⟩ := (withinBand t).2.2.2.2.1 h
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  have hu : d (t, 2) = band t 2 := by
    refine hU.resolve_left ?_
    intro eq
    have he := (minP (PWNext t)).trans hnext
    rw [eq] at he
    exact (not_lt_of_ge he) ((acrossBand t).2.2.1 h)
  have hl : d (t, 1) = band t 1 := by
    let u : Fin r := ⟨t.val - 1, by omega⟩
    have hn : PWNext u = t := by
      apply Fin.ext
      change (t.val - 1 + 1) % r = t.val
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt t.isLt]
    have hlt := (acrossBand u).2.2.2
    have hle := (hc u).2.2.2.2.2
    rw [hn] at hlt hle
    refine hL.resolve_right ?_
    intro eq
    rw [eq] at hle
    exact (not_lt_of_ge (hle.trans (maxQ u))) (hlt h)
  have hsep := (withinBand t).2.2.2.2.2 h
  rcases hp with rfl | rfl | rfl | rfl <;> omega

-- Coherence uses only comparisons between two entries of the plan.
private lemma transfer {c : PWPlan a r} {d : PWPlan n r} (hc : PWCoherent c)
    (h : ∀ u v, c u ≤ c v → d u ≤ d v) : PWCoherent d := by
  intro t
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hc t
  exact ⟨h _ _ h₁, h _ _ h₂, h _ _ h₃, h _ _ h₄, h _ _ h₅, h _ _ h₆⟩

private def names (k : ℕ) (t : Fin r) (p : Fin 4) (s : Finset (Fin a)) :
    Finset (PWReader k) :=
  s.image fun j => PWSlot k a t.val j.val (p.val % 2)

private def realizes (D : Fin (PWWidth r) → Finset (Fin a))
    (G : Fin (PWWidth r) → Finset (PWReader k)) : Prop :=
  ∀ t p, G (band t p) = names k t p (D (band t p))

private lemma groupNames (k : ℕ) (hr : 3 ≤ r) (D : Fin (PWWidth r) → Finset (Fin a)) :
    ∃ G : Fin (PWWidth r) → Finset (PWReader k), realizes D G := by
  let t (i : Fin (PWWidth r)) := (allBands hr i).choose
  let p (i : Fin (PWWidth r)) := (allBands hr i).choose_spec.choose
  have eq (i : Fin (PWWidth r)) : band (t i) (p i) = i :=
    (allBands hr i).choose_spec.choose_spec
  refine ⟨fun i => names k (t i) (p i) (D i), ?_⟩
  intro u q
  obtain ⟨ht, hp⟩ := sameBand (eq (band u q))
  simp only [names, ht, hp]

variable {D : Fin (PWWidth r) → Finset (Fin a)}
  {G : Fin (PWWidth r) → Finset (PWReader k)}

-- Any one name per group suffices. Use the same representative for both
-- occurrences of a group in block zero.
private lemma representatives (ho : ordered D) (hG : realizes D G)
    (hr : 3 ≤ r) (A : Finset (PWReader k)) (hit : ∀ i, (A ∩ G i).Nonempty) :
    ∃ c : PWPlan a r, PWCoherent c ∧ PWSelected k c ⊆ A := by
  have pick (i : Fin (PWWidth r)) :
      ∃ j ∈ D i, ∀ t p, band t p = i → PWSlot k a t.val j.val (p.val % 2) ∈ A := by
    obtain ⟨t, p, rfl⟩ := allBands hr i
    obtain ⟨x, hx⟩ := hit (band t p)
    obtain ⟨ha, hg⟩ := Finset.mem_inter.mp hx
    rw [hG t p] at hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨j, hj, ?_⟩
    intro u q h
    obtain ⟨ht, hp⟩ := sameBand h
    rw [ht, hp]
    exact ha
  let f (i : Fin (PWWidth r)) := (pick i).choose
  have inD (i : Fin (PWWidth r)) : f i ∈ D i := (pick i).choose_spec.1
  have mono : Monotone f := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (ho i j h _ (inD i) _ (inD j)).le
    · exact le_rfl
  refine ⟨fun u => f (band u.1 u.2), transfer (bandCoherent r) (fun _ _ h => mono h), ?_⟩
  intro x hx
  obtain ⟨⟨t, p⟩, _, rfl⟩ := Finset.mem_image.mp hx
  exact (pick (band t p)).choose_spec.2 t p rfl

private def distinctSlots (k a r : ℕ) : Prop :=
  ∀ (t u : Fin r) (j i : Fin a) (p q : ℕ), p < 2 → q < 2 →
    (PWSlot k a t.val j.val p = PWSlot k a u.val i.val q ↔ t = u ∧ j = i ∧ p = q)

-- Pass from the chosen departments to their group numbers. Coherence is
-- preserved since the intervals are ordered. Rigidity now forces all groups.
private lemma mustHit (ho : ordered D) (hG : realizes D G) (hr : 3 ≤ r)
    (heq : distinctSlots k a r) (A : Finset (PWReader k))
    (hA : A ⊆ Finset.univ.biUnion G) (c : PWPlan a r) (hc : PWCoherent c)
    (hsel : PWSelected k c ⊆ A) : ∀ i, (A ∩ G i).Nonempty := by
  have groupOf (u : Fin r × Fin 4) : ∃ i, c u ∈ D i ∧ (A ∩ G i).Nonempty ∧
      ∃ q : Fin 4, q.val % 2 = u.2.val % 2 ∧ i = band u.1 q := by
    let x := PWSlot k a u.1.val (c u).val (u.2.val % 2)
    have hx : x ∈ A := hsel (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hA hx)
    obtain ⟨t, p, rfl⟩ := allBands hr i
    have hit : (A ∩ G (band t p)).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx, hi⟩⟩
    rw [hG t p] at hi
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hi
    have e := (heq t u.1 j (c u) _ _ (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))).mp hjx
    refine ⟨band t p, ?_, hit, p, e.2.2, congrArg (fun s => band s p) e.1⟩
    rw [← e.2.1]
    exact hj
  let d : PWPlan (PWWidth r) r := fun u => (groupOf u).choose
  have coherent : PWCoherent d := transfer hc fun u v h =>
    indexLe ho (groupOf u).choose_spec.1 (groupOf v).choose_spec.1 h
  have eq := forced d coherent fun t p => (groupOf (t, p)).choose_spec.2.2
  intro i
  obtain ⟨t, p, rfl⟩ := allBands hr i
  rw [← eq t p]
  exact (groupOf (t, p)).choose_spec.2.1

private lemma shape (ho : ordered D) (hG : realizes D G) (hr : 3 ≤ r)
    (heq : distinctSlots k a r)
    (hdept : ∀ (t : Fin r) (j i : Fin a) (p : ℕ), p < 2 →
      (PWSlot k a t.val j.val p ∈ PWDept k a i.val ↔ j = i))
    (hnames : ∀ (t : Fin r) (j : Fin a) (p : ℕ), p < 2 →
      PWSlot k a t.val j.val p ∈ PWNames k a) :
    (∀ i, (G i).card = (D i).card) ∧ (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
    PWReport a PWOfferMode.single (Finset.univ.biUnion G) := by
  have locate (i : Fin (PWWidth r)) (x : PWReader k) (hx : x ∈ G i) :
      ∃ j ∈ D i, x ∈ PWNames k a ∧ ∀ l : Fin a, x ∈ PWDept k a l.val ↔ j = l := by
    obtain ⟨t, p, rfl⟩ := allBands hr i
    rw [hG t p] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j, hj, hnames t j _ (Nat.mod_lt _ (by decide)),
      fun l => hdept t j l _ (Nat.mod_lt _ (by decide))⟩
  have single (i : Fin (PWWidth r)) (l : Fin a) (x : PWReader k)
      (hx : x ∈ G i) (hl : x ∈ PWDept k a l.val) :
      l ∈ D i ∧ ∀ y ∈ G i, y ∈ PWDept k a l.val → x = y := by
    obtain ⟨t, p, rfl⟩ := allBands hr i
    rw [hG t p] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have e := (hdept t j l _ (Nat.mod_lt _ (by decide))).mp hl
    subst j
    refine ⟨hj, ?_⟩
    intro y hy hyl
    rw [hG t p] at hy
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
    have e := (hdept t m l _ (Nat.mod_lt _ (by decide))).mp hyl
    rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨t, p, rfl⟩ := allBands hr i
    rw [hG t p]
    apply Finset.card_image_of_injective
    intro j l h
    exact ((heq t t j l _ _ (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide))).mp h).2.1
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨l, hl, _, h⟩ := locate i x hi
    exact hij (uniqueIndex ho hl (single j l x hj ((h l).mpr rfl)).1)
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, _, h, _⟩ := locate i x hi
    exact h
  · intro l
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx', hxl⟩ := Finset.mem_inter.mp hx
    obtain ⟨hy', hyl⟩ := Finset.mem_inter.mp hy
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx'
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy'
    obtain ⟨hli, he⟩ := single i l x hi hxl
    have e := uniqueIndex ho hli (single j l y hj hyl).1
    subst j
    exact he y hj hyl

/-- Use consecutive departments for the groups, leaving any surplus silent.
The two implications follow by transporting the six comparisons between
department indices and group numbers. -/
theorem S_bands_v1 (coherence : T_coherence) (count : T_plan_count) : T_bands := by
  intro k a r hk ha hr hodd hn b _ hs
  obtain ⟨D, hcard, ho⟩ := intervals b hs
  obtain ⟨G, hG⟩ := groupNames k hr D
  obtain ⟨heq, hdept, hnames, _⟩ := count k a r hk ha hr hodd hn
  obtain ⟨hc, hd, hreport⟩ := shape ho hG hr heq hdept hnames
  refine ⟨G, fun i => (hc i).trans (hcard i), hd, hreport, ?_⟩
  intro A hA
  rw [coherence k a r hk ha hr hodd hn A]
  constructor
  · rintro ⟨c, hcoh, hsel⟩
    exact mustHit ho hG hr heq A hA c hcoh hsel
  · exact representatives ho hG hr A

end ProtectiveWithdrawal.Cards
