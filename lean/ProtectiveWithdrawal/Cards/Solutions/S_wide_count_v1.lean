module

public import ProtectiveWithdrawal.Cards.Theorems.T_wide_count
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card

@[expose] public section

namespace ProtectiveWithdrawal.Cards

private abbrev Point (d : ℕ) := Fin d → ℕ

private def digit (i b : ℕ) := (b >>> (5*i)) &&& 31

private def point (i d b : ℕ) : Point d := fun j => digit (i+j.val) b

private def put {d : ℕ} (k : ℕ) (x : Point d) : Point (d+1) :=
  Fin.cons (α := fun _ => ℕ) k x

private lemma head_put {d k} (x : Point d) : put k x 0 = k := by
  simp [put]

private lemma put_le {d k l} {x y : Point d} :
    put k x ≤ put l y ↔ k ≤ l ∧ x ≤ y :=
  Fin.cons_le_cons

private lemma point_put (i d b : ℕ) :
    point i (d+1) b = put (digit i b) (point (i+1) d b) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [point, put]
  | succ j => simp [point, put, Nat.add_right_comm i 1 j.val, Nat.add_assoc]

private lemma point_eq {i b b' : ℕ} (d : ℕ)
    (h : b >>> (5*i) = b' >>> (5*i)) : point i d b = point i d b' := by
  funext j
  simp only [point, digit, Nat.mul_add, Nat.shiftRight_add, h]

private lemma bits (l : List Bool) (j : ℕ) :
    (PWBoxBits l).testBit j = true ↔ l[j]? = some true := by
  induction l generalizing j with
  | nil => simp [PWBoxBits]
  | cons b l ih =>
    change (2*PWBoxBits l + b.toNat).testBit j = true ↔ _
    cases j with
    | zero => cases b <;> simp [Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, show (2 * PWBoxBits l + b.toNat) / 2 = PWBoxBits l by
        have : b.toNat ≤ 1 := by cases b <;> decide
        omega, ih]
      rfl

private lemma exact_bit {boxes : List ℕ} {i k j b : ℕ} (hj : boxes[j]? = some b) :
    (PWWideMask boxes i k).1.testBit j = true ↔ digit i b = k := by
  simp only [PWWideMask, bits, List.getElem?_map, hj, Option.map_some, Option.some.injEq,
    beq_iff_eq, digit]

private def Link (boxes : List ℕ) (i s h : ℕ) : Prop :=
  ∀ j, h.testBit j = true → ∃ x y, boxes[j]? = some x ∧ boxes[s+j]? = some y ∧
    x >>> (5*i) = y >>> (5*i)

private def Reach (boxes : List ℕ) (i k a : ℕ) : Prop :=
  ∀ j b, boxes[j]? = some b → a.testBit j = true →
    ∃ y ∈ boxes, digit i y = k ∧ b >>> (5*(i+1)) = y >>> (5*(i+1))

private lemma spread {boxes : List ℕ} {i k : ℕ} (n : ℕ) {s h a : ℕ}
    (hl : Link boxes (i+1) s h) (ha : Reach boxes i k a) :
    Reach boxes i k (PWBoxSpread n s h a) := by
  induction n generalizing s h a with
  | zero => exact ha
  | succ n ih =>
    rw [PWBoxSpread]
    apply ih
    · intro j hj
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hj
      obtain ⟨x,y,hx,hy,e⟩ := hl j hj.1
      obtain ⟨w,z,hw,hz,f⟩ := hl (s+j) hj.2
      have := Option.some.inj (hy.symm.trans hw)
      subst w
      exact ⟨x,z,hx,by rwa [Nat.add_assoc], e.trans f⟩
    · intro j b hb hj
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
      rcases hj with (hj | ⟨hj,hj'⟩) | ⟨hs,hj,hj'⟩
      · exact ha _ _ hb hj
      · obtain ⟨x,y,hx,hy,e⟩ := hl j hj
        have := Option.some.inj (hb.symm.trans hx)
        subst x
        obtain ⟨z,hz,hk,f⟩ := ha _ _ hy hj'
        exact ⟨z,hz,hk,e.trans f⟩
      · obtain ⟨x,y,hx,hy,e⟩ := hl (j-s) hj
        rw [Nat.add_sub_of_le hs] at hy
        have := Option.some.inj (hb.symm.trans hy)
        subst y
        obtain ⟨z,hz,hk,f⟩ := ha _ _ hx hj'
        exact ⟨z,hz,hk,e.symm.trans f⟩

private lemma expand_bit (boxes : List ℕ) (i k : ℕ) :
    Reach boxes i k (PWWideMask boxes i k).2 := by
  unfold PWWideMask
  apply spread
  · intro j hj
    rw [bits, List.getElem?_zipWith_eq_some] at hj
    obtain ⟨x,y,hx,hy,hxy⟩ := hj
    rw [List.getElem?_tail, Nat.add_comm j] at hy
    exact ⟨x,y,hx,hy,beq_iff_eq.mp hxy⟩
  · intro j b hb hj
    exact ⟨b, List.mem_iff_getElem?.mpr ⟨j,hb⟩, (exact_bit hb).mp hj, rfl⟩

-- A node summarizes a finite downset relative to P. Its marked points
-- are generators, meaning that they belong to the set and dominate it.
-- Their predicate G depends only on the point, even for repeated suffixes.
private def Summary (boxes : List ℕ) (i d : ℕ) (P : Point d → Prop)
    (t : PWBoxNode) (C : Finset (Point d)) (G : Point d → Prop) : Prop :=
  C.card = t.2.2.1 ∧
  (∀ x ∈ C, P x) ∧
  (∀ x ∈ C, ∀ y ≤ x, P y → y ∈ C) ∧
  (∀ x, G x → x ∈ C) ∧
  (∀ x ∈ C, ∃ b ∈ boxes, G (point i d b) ∧ x ≤ point i d b) ∧
  (∀ j b, boxes[j]? = some b → (t.1.testBit j = true ↔ point i d b ∈ C)) ∧
  (∀ j b, boxes[j]? = some b → (t.2.1.testBit j = true ↔ G (point i d b)))

private def Sound (boxes : List ℕ) (i d : ℕ) (t : PWBoxNode) : Prop :=
  t.2.2.2 = true → ∃ C G, Summary boxes i d (fun _ => True) t C G

private def Slice (boxes : List ℕ) (i d k high : ℕ) (t : PWBoxNode) : Prop :=
  t.2.2.2 = true →
    ∃ C G, Summary boxes i (d+1) (fun x => k ≤ x 0) t C G ∧
      ∀ j b, boxes[j]? = some b →
        (high.testBit j = true ↔ put k (point (i+1) d b) ∈ C)

private lemma empty_summary (boxes : List ℕ) (i d : ℕ) (P : Point d → Prop) :
    Summary boxes i d P PWBoxZero ∅ (fun _ => False) := by
  simp [Summary, PWBoxZero]

private lemma bit_subset {a b : ℕ} (h : a &&& b = b) {j} (hj : b.testBit j = true) :
    a.testBit j = true := by
  have he := congrArg (fun u : ℕ => u.testBit j) h
  simpa [hj] using he

private lemma bit_diff (a b j : ℕ) :
    (a &&& (a ^^^ b)).testBit j = true ↔ a.testBit j = true ∧ ¬ b.testBit j = true := by
  rw [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

private lemma unput {d} (x : Point (d+1)) : ∃ k y, x = put (d := d) k y :=
  ⟨x 0, Fin.tail x, by simp [put]⟩

private lemma put_inj {d k l} {x y : Point d} :
    put k x = put l y ↔ k = l ∧ x = y :=
  Fin.cons_inj

private lemma slice_join {boxes : List ℕ} {i d k high : ℕ} {c t : PWBoxNode}
    (hc : Sound boxes (i+1) d c) (ht : Slice boxes i d (k+1) high t) :
    Slice boxes i d k c.1 (PWBoxJoin (PWWideMask boxes i k) c high t) := by
  classical
  intro hok
  simp only [PWBoxJoin, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨ht',hc'⟩,hnest⟩,hmark⟩ := hok
  obtain ⟨C,G,hcard,_,hdown,hsub,hcover,hmem,hgen⟩ := hc hc'
  obtain ⟨S,F,⟨scard,slo,sdown,ssub,scover,smem,sgen⟩,shigh⟩ := ht ht'
  let U := S ∪ C.image (put k)
  let B := fun x : Point (d+1) => F x ∨
    (x 0 = k ∧ G (Fin.tail x) ∧ put (k+1) (Fin.tail x) ∉ S)
  have hu (l : ℕ) (y : Point d) :
      put l y ∈ U ↔ put l y ∈ S ∨ (l = k ∧ y ∈ C) := by
    simp [U, put_inj, eq_comm, and_comm]
  have hb (l : ℕ) (y : Point d) :
      B (put l y) ↔ F (put l y) ∨ (l = k ∧ G y ∧ put (k+1) y ∉ S) := by
    simp only [B, put, Fin.cons_zero, Fin.tail_cons]
  have lower (l : ℕ) (y : Point d) (hy : put l y ∈ S) : k+1 ≤ l := by
    simpa only [head_put] using slo _ hy
  have nested (l : ℕ) (y : Point d) (hy : put l y ∈ S) : y ∈ C := by
    obtain ⟨b,hb',hf,hdom⟩ := scover _ hy
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb'
    rw [point_put, put_le] at hdom
    have hi : put (k+1) (point (i+1) d b) ∈ S := by
      have hs := ssub _ hf
      rw [point_put] at hs
      exact sdown _ hs _ (put_le.mpr ⟨le_trans (lower l y hy) hdom.1, le_rfl⟩)
        (by simp [head_put])
    exact hdown _ ((hmem j b hj).mp (bit_subset hnest ((shigh j b hj).mpr hi))) _ hdom.2 trivial
  have lift (x : Point (d+1)) (hx : x ∈ S) :
      ∃ b ∈ boxes, B (point i (d+1) b) ∧ x ≤ point i (d+1) b := by
    obtain ⟨b,bb,hf,hdom⟩ := scover _ hx
    exact ⟨b,bb,Or.inl hf,hdom⟩
  refine ⟨U,B,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have dis : Disjoint S (C.image (put k)) := by
      apply Finset.disjoint_left.mpr
      intro x hx him
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp him
      exact Nat.not_succ_le_self k (lower _ _ hx)
    have inj : Function.Injective (put (d := d) k) :=
      fun _ _ h => (put_inj.mp h).2
    dsimp only [U, PWBoxJoin]
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj, scard, hcard]
  · intro x hx
    obtain ⟨l,y,rfl⟩ := unput x
    rw [head_put]
    rcases (hu _ _).mp hx with hs | ⟨rfl,_⟩
    · exact Nat.le_of_succ_le (lower _ _ hs)
    · exact le_rfl
  · intro x hx z hzx hk
    obtain ⟨l,y,rfl⟩ := unput x
    obtain ⟨r,w,rfl⟩ := unput z
    rw [head_put] at hk
    obtain ⟨hr,hw⟩ := put_le.mp hzx
    apply (hu _ _).mpr
    rcases (hu _ _).mp hx with hs | ⟨rfl,hy⟩
    · by_cases h : r = k
      · exact Or.inr ⟨h,hdown _ (nested _ _ hs) _ hw trivial⟩
      · exact Or.inl (sdown _ hs _ hzx (by simp only [head_put]; omega))
    · exact Or.inr ⟨le_antisymm hr hk,hdown _ hy _ hw trivial⟩
  · intro x hx
    obtain ⟨l,y,rfl⟩ := unput x
    apply (hu _ _).mpr
    rcases (hb _ _).mp hx with hf | ⟨e,hg,_⟩
    · exact Or.inl (ssub _ hf)
    · exact Or.inr ⟨e,hsub _ hg⟩
  · intro x hx
    obtain ⟨l,y,rfl⟩ := unput x
    rcases (hu _ _).mp hx with hs | ⟨he,hy⟩
    · exact lift _ hs
    subst l
    obtain ⟨b,hb',hg,hdom⟩ := hcover _ hy
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb'
    by_cases hh : put (k+1) (point (i+1) d b) ∈ S
    · obtain ⟨z,hz,bz,hd⟩ := lift _ hh
      exact ⟨z,hz,bz,le_trans (put_le.mpr ⟨Nat.le_succ k,hdom⟩) hd⟩
    · have hm := (bit_diff c.2.1 high j).mpr
        ⟨(hgen j b hj).mpr hg, fun h => hh ((shigh j b hj).mp h)⟩
      obtain ⟨z,hz,hk,heq⟩ := expand_bit boxes i k j b hj (bit_subset hmark hm)
      refine ⟨z,hz,?_⟩
      rw [point_put, hk, ← point_eq d heq, hb, put_le]
      exact ⟨Or.inr ⟨rfl,hg,hh⟩,le_rfl,hdom⟩
  · intro j b hj
    simp only [PWBoxJoin, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
      Bool.and_eq_true, smem j b hj, exact_bit hj, hmem j b hj, point_put i d, hu]
  · intro j b hj
    simp only [PWBoxJoin, Nat.testBit_or, Bool.or_eq_true, sgen j b hj]
    rw [Nat.testBit_and, Bool.and_eq_true, exact_bit hj, bit_diff, hgen j b hj,
      shigh j b hj, point_put, hb]
  · intro j b hj
    rw [hmem j b hj, hu]
    have hn : put k (point (i+1) d b) ∉ S :=
      fun hs => Nat.not_succ_le_self k (lower _ _ hs)
    simp [hn]

private lemma branch_slice {boxes : List ℕ} {i d : ℕ} {c : ℕ → PWBoxNode}
    (hc : ∀ k, Sound boxes (i+1) d (c k)) (n k : ℕ) :
    Slice boxes i d k (if n == 0 then 0 else (c k).1)
      (PWBoxBranches (PWWideMask boxes i) c n k) := by
  induction n generalizing k with
  | zero =>
    intro _
    exact ⟨∅, fun _ => False, empty_summary _ _ _ _, by simp⟩
  | succ n ih =>
    rw [PWBoxBranches, ite_eq_right (by simp)]
    exact slice_join (hc k) (ih (k+1))

private lemma branch_sound {boxes : List ℕ} {i d : ℕ} {c : ℕ → PWBoxNode}
    (hc : ∀ k, Sound boxes (i+1) d (c k)) :
    Sound boxes i (d+1) (PWBoxBranches (PWWideMask boxes i) c 5 0) := by
  intro h
  obtain ⟨C,G,hcg,_⟩ := branch_slice hc 5 0 h
  exact ⟨C,G,by simpa using hcg⟩

private lemma sound_zero (boxes : List ℕ) (i d : ℕ) :
    Sound boxes i d PWBoxZero :=
  fun _ => ⟨∅, fun _ => False, empty_summary _ _ _ _⟩

private lemma full_bit {boxes : List ℕ} {j b : ℕ} (hj : boxes[j]? = some b) :
    (2^boxes.length - 1 : ℕ).testBit j = true := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hj
  simp [h]

private lemma terminal_sound (boxes : List ℕ) (i : ℕ) :
    Sound boxes i 0 (2^boxes.length - 1, 2^boxes.length - 1, 1, boxes.length != 0) := by
  intro hok
  obtain ⟨b,hb⟩ : ∃ b, b ∈ boxes := by
    cases boxes with
    | nil => simp at hok
    | cons b bs => exact ⟨b,List.mem_cons_self⟩
  let z := point i 0 b
  have hz (x : Point 0) : x = z := funext fun j => Fin.elim0 j
  have hm (x : Point 0) : x ∈ ({z} : Finset (Point 0)) :=
    Finset.mem_singleton.mpr (hz _)
  refine ⟨{z},fun _ => True,?_,fun _ _ => trivial,fun _ _ y _ _ => hm y,
    fun x _ => hm x,?_,?_,?_⟩
  · exact Finset.card_singleton z
  · intro x _
    exact ⟨b,hb,trivial,le_of_eq (hz x)⟩
  · intro j a hj
    exact iff_of_true (full_bit hj) (hm _)
  · intro j a hj
    exact iff_of_true (full_bit hj) trivial

private lemma getD_prop {α : Type} {p : α → Prop} {xs : List α} {x : α}
    (hx : p x) (hs : ∀ a ∈ xs, p a) (j : ℕ) : p (xs.getD j x) := by
  rw [List.getD_eq_getElem?_getD]
  cases he : xs[j]? with
  | none => exact hx
  | some a => exact hs a (List.mem_iff_getElem?.mpr ⟨j,he⟩)

private def Table (boxes : List ℕ) (i d : ℕ) (t : List (List ℕ)) : Prop :=
  ∀ b ∈ t.map (List.map (PWWideUnpack boxes.length)), ∀ n ∈ b, Sound boxes i d n

private lemma fetch {boxes : List ℕ} {i d : ℕ} {t : List (List ℕ)}
    (h : Table boxes i d t) (j : ℕ) :
    Sound boxes i d (PWWideGet boxes.length t j) := by
  unfold PWWideGet
  apply getD_prop (p := fun x => Sound boxes i d (PWWideUnpack boxes.length x))
  · intro hok
    change false = true at hok
    contradiction
  · apply getD_prop (p := fun b : List ℕ =>
      ∀ x ∈ b, Sound boxes i d (PWWideUnpack boxes.length x)) (by simp)
    intro b hb x hx
    exact h _ (List.mem_map.mpr ⟨b,hb,rfl⟩) _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

private lemma leaves {boxes : List ℕ} {neg : Bool} {t : List (List ℕ)}
    (h : PWWideLeaves neg boxes.length t) : Table boxes 15 0 t := by
  unfold Table
  simp only [PWWideLeaves] at h
  rw [h]
  split
  · intro b hb n hn
    obtain rfl := List.mem_singleton.mp hb
    rcases List.mem_cons.mp hn with rfl | hn
    · exact terminal_sound _ _
    · obtain rfl := List.mem_singleton.mp hn
      exact sound_zero _ _ _
  · intro b hb n hn
    obtain rfl := List.mem_singleton.mp hb
    rcases List.mem_cons.mp hn with rfl | hn
    · exact sound_zero _ _ _
    · obtain rfl := List.mem_singleton.mp hn
      exact terminal_sound _ _

private lemma replace_masks {m m' : ℕ → ℕ × ℕ} {c : ℕ → PWBoxNode}
    (hm : ∀ k < 5, m k = m' k) (n k : ℕ) (h : n+k ≤ 5) :
    PWBoxBranches m c n k = PWBoxBranches m' c n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [PWBoxBranches, PWBoxBranches, hm k (by omega), ih (k+1) (by omega)]

private lemma transition {boxes : List ℕ} {neg : Bool} {i d : ℕ} {ms : List (ℕ × ℕ)}
    {edges child parent : List (List ℕ)}
    (hm : ∀ k < 5, ms.getD k (0,0) = PWWideMask boxes i k)
    (hs : PWWideStep neg boxes.length ms edges child parent)
    (hc : Table boxes (i+1) d child) : Table boxes i (d+1) parent := by
  intro b hb n hn
  obtain ⟨words,hw,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hw
  have eqn := hs j (List.getElem?_eq_some_iff.mp hj).1
  unfold PWWideBlock at eqn
  have e : parent.getD j [] = words := by simp [List.getD_eq_getElem?_getD, hj]
  rw [e] at eqn
  rw [← eqn] at hn
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hn
  rw [replace_masks (m := fun k => ms.getD k (0,0)) hm 5 0 (by decide)]
  exact branch_sound (fun k => fetch hc (PWWideChild neg r k))

private lemma run_sound {boxes : List ℕ} {neg : Bool} {m : ℕ → List (ℕ × ℕ)}
    {edge tab : ℕ → List (List ℕ)}
    (hm : PWWideMasks boxes m) (hl : PWWideLeaves neg boxes.length (tab 15))
    (hs : ∀ i < 15, PWWideStep neg boxes.length (m i) (edge i) (tab (i+1)) (tab i))
    (i d : ℕ) (hd : i+d = 15) : Table boxes i d (tab i) := by
  induction d generalizing i with
  | zero =>
    have : i = 15 := by omega
    subst i
    exact leaves hl
  | succ d ih =>
    have hi : i < 15 := by omega
    exact transition (hm i hi) (hs i hi) (ih (i+1) (by omega))

/-- Induct on the remaining coordinates. Valid rows are finite downsets
covered by their generators. The root also contains every corner. -/
theorem S_wide_count_v1 : T_wide_count := by
  intro boxes w neg m edge tab count hw hm hl hs hcheck
  subst w
  simp only [PWWideRoot, Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨hok,hall⟩,hn⟩ := hcheck
  obtain ⟨C,G,hcard,_,hdown,_,hcover,hmem,_⟩ :=
    fetch (run_sound hm hl hs 0 15 rfl) 1 hok
  refine Eq.trans (Nat.subtype_card C ?_) (hcard.trans hn)
  intro x
  have hpoint (b : ℕ) : point 0 15 b =
      fun j => (b >>> (5*j.val)) &&& 31 := by
    funext j
    simp [point, digit]
  constructor
  · intro hx
    obtain ⟨b,hb,_,hdom⟩ := hcover _ hx
    rw [hpoint] at hdom
    exact ⟨b,hb,hdom⟩
  · rintro ⟨b,hb,hdom⟩
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    have hm := (hmem j b hj).mp (by rw [hall]; exact full_bit hj)
    exact hdown _ hm _ (by rw [hpoint]; exact hdom) trivial

end ProtectiveWithdrawal.Cards
