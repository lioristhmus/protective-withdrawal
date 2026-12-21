module

public import ProtectiveWithdrawal.Cards.Theorems.T_day_layout
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {α β : Type} [DecidableEq α]

/-- A second exclusion is affordable when at least three readers work. -/
private lemma chooseShift (A : Finset α) (a b : α) (p : Prop)
    (h : 1 < A.card) (hp : p → 2 < A.card) :
    ∃ x ∈ A, x ≠ a ∧ (p → x ≠ b) := by
  have h₃ : A.card - 1 ≤ (A.erase a).card := Finset.pred_card_le_card_erase
  by_cases h₁ : p
  · have h₂ := hp h₁
    have hpos : 0 < ((A.erase a).erase b).card := by
      have h₄ : (A.erase a).card - 1 ≤ ((A.erase a).erase b).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hb, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨ha, hx⟩ := Finset.mem_erase.mp hx
    exact ⟨x, hx, ha, fun _ => hb⟩
  · have hpos : 0 < (A.erase a).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨ha, hx⟩ := Finset.mem_erase.mp hx
    exact ⟨x, hx, ha, fun h' => (h₁ h').elim⟩

/-- Reduce a finite total without increasing any individual reading count. -/
private lemma clipFirst (s : Finset α) (f : α → ℕ) (q : ℕ)
    (hq : q ≤ ∑ i ∈ s, f i) :
    ∃ g : α → ℕ, (∑ i ∈ s, g i) = q ∧ ∀ i, g i ≤ f i := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    rw [Finset.sum_empty] at hq
    exact ⟨fun _ => 0, by rw [Finset.sum_empty]; omega, fun _ => Nat.zero_le _⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hq
    obtain ⟨g, hg, hgf⟩ := ih (q - f a) (by omega)
    refine ⟨fun i => if a = i then min q (f a) else g i, ?_, ?_⟩
    · rw [Finset.sum_insert ha, ite_eq_left rfl]
      have he : (∑ i ∈ s, if a = i then min q (f a) else g i) = ∑ i ∈ s, g i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_right (fun h : a = i => ha (h.symm ▸ hi))
      rw [he, hg]
      omega
    · intro i
      by_cases hi : a = i
      · subst i
        simp
      · simpa [hi] using hgf i

private def hit (o : Option α) (i : α) : ℕ :=
  if o = some i then 1 else 0

private def countOpt (o : Option β) : ℕ :=
  match o with
  | none => 0
  | some _ => 1

private def book (o : Option β) (x i : α) : ℕ :=
  if x = i then countOpt o else 0

private lemma sumHit [Fintype α] (o : Option α) :
    (∑ i, hit o i) = countOpt o := by
  cases o <;> simp [hit, countOpt]

private lemma sumBook [Fintype α] (o : Option β) (x : α) :
    (∑ i, book o x i) = countOpt o := by
  simp [book]

/-- A return uses only its assigned column. An idle reservation still
counts as a whole shift when computing nominal intake. -/
private lemma column [Fintype α] (o : Option α) (slot : Option β) (x j : α)
    (h : countOpt o ≤ countOpt slot) :
    (∑ i, if x = j then hit o i else 0) ≤ book slot x j := by
  by_cases hx : x = j
  · simpa only [hx, ↓reduceIte, book, sumHit] using h
  · simp [book, hx]

private lemma booked (o : Option β) (x i : α) :
    book o x i ≠ 0 → o ≠ none ∧ x = i ∧ book o x i = 1 := by
  cases o <;> by_cases hx : x = i <;> simp [book, countOpt, hx]

private lemma reservedBound (A : Finset α) (low : Option (Option α)) (dbl : Option α)
    (x y : α) (hx : x ∈ A) (hy : y ∈ A)
    (hd : ∀ i, dbl = some i → i ∈ A)
    (hxd : low ≠ none → dbl ≠ some x) (hyd : dbl ≠ some y)
    (hyx : low ≠ none → dbl ≠ none → y ≠ x) (i : α) :
    book low x i + hit dbl i + book dbl y i ≤ if i ∈ A then 1 else 0 := by
  by_cases hl : book low x i = 0
  · rw [hl, Nat.zero_add]
    by_cases hb : book dbl y i = 0
    · rw [hb, Nat.add_zero]
      by_cases hi : dbl = some i
      · simp [hit, hi, hd i hi]
      · simp [hit, hi]
    · obtain ⟨_, rfl, h⟩ := booked _ _ _ hb
      simp [hit, h, hyd, hy]
  · obtain ⟨hlow, rfl, h⟩ := booked _ _ _ hl
    have hb : book dbl y x = 0 := by
      by_contra hn
      obtain ⟨hdbl, he, _⟩ := booked _ _ _ hn
      exact hyx hlow hdbl he
    simp [hit, hxd hlow, hx, h, hb]

/-- Reserve two different colleagues if the low and double coincide.
Subtract all changed shifts before adding back two first readings at the
double's owner, then trim to demand while preserving all check capacity. -/
theorem S_day_layout_v1 : T_day_layout := by
  unfold T_day_layout
  intro k hk e low mark dbl q hcard hsep hm hd hsmall hq
  let A := PWActive e
  have htwo : 1 < A.card := by rw [show A.card = k + 1 from hcard]; omega
  let p := low ≠ none ∧ (mark ≠ none ∨ dbl ≠ none)
  have hthree : p → 2 < A.card := by
    rintro ⟨hl, h⟩
    have hk' : k ≠ 1 := by
      intro he
      obtain ⟨hm', hd'⟩ := hsmall he hl
      exact h.elim (fun hh => hh hm') (fun hh => hh hd')
    change 2 < (PWActive e).card
    omega
  obtain ⟨x, hx, hxo, hxs⟩ := chooseShift A (low.join.getD e)
    ((mark.or dbl).getD e) p htwo hthree
  obtain ⟨y, hy, hyo, hys⟩ := chooseShift A (dbl.getD e) x p htwo hthree
  have hxl : low.join ≠ some x := fun h => hxo (by rw [h]; rfl)
  have hxm (hl : low ≠ none) : mark ≠ some x := by
    intro h
    exact hxs ⟨hl, Or.inl (by simp [h])⟩ (by rw [h]; rfl)
  have hxd (hl : low ≠ none) : dbl ≠ some x := by
    intro h
    have hn : dbl ≠ none := by simp [h]
    exact hxs ⟨hl, Or.inr hn⟩ (by rw [hsep.resolve_right hn, h]; rfl)
  have hyd : dbl ≠ some y := fun h => hyo (by rw [h]; rfl)
  have hyx (hl : low ≠ none) (hb : dbl ≠ none) : y ≠ x := hys ⟨hl, Or.inr hb⟩
  let own (i : PWReader k) :=
    (if i ∈ A then 1 else 0) - (book low x i + hit dbl i + book dbl y i)
  let full (i : PWReader k) := own i + 2 * hit dbl i
  have balance (i : PWReader k) :
      own i + (book low x i + hit dbl i + book dbl y i) =
        if i ∈ A then 1 else 0 :=
    Nat.sub_add_cancel (reservedBound A low dbl x y hx hy hd hxd hyd hyx i)
  have hfull : q ≤ ∑ i, full i := by
    have hb := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => balance i)
    have ha : (∑ i : PWReader k, if i ∈ A then 1 else 0) = k + 1 := by
      simpa [Finset.sum_boole] using (show A.card = k + 1 from hcard)
    rw [ha] at hb
    simp only [Finset.sum_add_distrib, sumBook, sumHit] at hb
    simp only [full, Finset.sum_add_distrib, ← Finset.mul_sum, sumHit]
    have hl : countOpt low = if low = none then 0 else 1 := by
      cases low <;> rfl
    rw [hl] at hb
    split at hq <;> rename_i h <;> simp only [h, ↓reduceIte] at hb <;> omega
  obtain ⟨first, hf, hle⟩ := clipFirst Finset.univ full q hfull
  let back (i : PWReader k) := hit low.join i + hit dbl i
  let route (i j : PWReader k) :=
    (if x = j then hit low.join i else 0) + (if y = j then hit dbl i else 0)
  let d : PWDay k := (e, first, own, fun _ => 0, back)
  refine ⟨d, rfl, ⟨hf, route, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hx0 : (if x = i then hit low.join i else 0) = 0 := by
      split
      · next h => rw [← h]; exact ite_eq_right hxl
      · rfl
    have hy0 : (if y = i then hit dbl i else 0) = 0 := by
      split
      · next h => rw [← h]; exact ite_eq_right hyd
      · rfl
    exact congrArg₂ Nat.add hx0 hy0
  · intro i
    change (∑ j, route i j) = 0 + back i
    simp [route, Finset.sum_add_distrib, back]
  · intro j
    change first j + own j + 2 * (∑ i, route i j) ≤ if j ∈ A then 2 else 0
    have hc := column low.join low x j (by
      cases low with
      | none => exact le_rfl
      | some o =>
        cases o
        · exact Nat.zero_le _
        · exact le_rfl)
    have hd' := column dbl dbl y j le_rfl
    have hb := balance j
    have hf' : first j ≤ own j + 2 * hit dbl j := hle j
    unfold route
    rw [Finset.sum_add_distrib]
    by_cases hj : j ∈ A <;> simp only [hj, ↓reduceIte] at hb ⊢ <;> omega
  · intro i
    change 0 = 0 ∧ back i = _ ∧ own i ≤ 1 ∧ (mark = some i → own i = 1) ∧
      (low = none → dbl = none → i ∈ A → own i = 1) ∧ first i ≤ _ ∧
      (0 < first i → i ∈ A)
    have hb := balance i
    refine ⟨rfl, ?_, ?_, ?_, ?_, hle i, ?_⟩
    · unfold back hit
      cases low <;> simp
    · split at hb <;> omega
    · intro hmi
      have hd' := hsep.resolve_left (by simp [hmi])
      have hl : book low x i = 0 := by
        by_contra hn
        obtain ⟨hl', he, _⟩ := booked _ _ _ hn
        exact hxm hl' (he.symm ▸ hmi)
      have hi : i ∈ A := hm i hmi
      rw [hl] at hb
      simpa [hi, hd', hit, book, countOpt] using hb
    · intro hl hd' hi
      simpa [hi, hl, hd', hit, book, countOpt] using hb
    · intro hfi
      have hf' : first i ≤ own i + 2 * hit dbl i := hle i
      by_contra hn
      rw [ite_eq_right hn] at hb
      omega

end ProtectiveWithdrawal.Cards
