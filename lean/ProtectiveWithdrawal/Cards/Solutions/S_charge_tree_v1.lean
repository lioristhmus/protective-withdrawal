module

public import ProtectiveWithdrawal.Cards.Theorems.T_charge_tree
public import ProtectiveWithdrawal.Cards.Theorems.T_power_mean
public import ProtectiveWithdrawal.Cards.Theorems.T_power_potential
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {a v n : ℕ} {L : Type} [Fintype L]

private def charges (f : Fin a → ℕ) : Multiset ℕ :=
  (Finset.univ.filter (fun j => 0 < f j)).val.map f

private def clearAt (i : Fin a) (f : Fin a → ℕ) (j : Fin a) : ℕ :=
  if j = i then 0 else f j

private lemma charges_nil {f : Fin a → ℕ} (h : charges f = 0) (i : Fin a) :
    f i = 0 := by
  by_contra hn
  have hi : f i ∈ charges f :=
    Multiset.mem_map_of_mem f (show i ∈ Finset.univ.filter (fun j => 0 < f j) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn⟩)
  rw [h] at hi
  exact Multiset.notMem_zero _ hi

-- Removing the head count removes one occurrence even when there are ties.
private lemma charges_cons {f : Fin a → ℕ} {qs : List ℕ}
    (h : charges f = (↑(n :: qs) : Multiset ℕ)) :
    ∃ i, f i = n ∧ charges (clearAt i f) = (qs : Multiset ℕ) := by
  let s := Finset.univ.filter (fun j => 0 < f j)
  change s.val.map f = n ::ₘ (qs : Multiset ℕ) at h
  have hn : n ∈ s.val.map f := h.symm ▸ Multiset.mem_cons_self _ _
  obtain ⟨i, hi, hi'⟩ := Multiset.mem_map.mp hn
  refine ⟨i, hi', ?_⟩
  have he : Finset.univ.filter (fun j => 0 < clearAt i f j) = s.erase i := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    by_cases hj : j = i <;> simp [clearAt, hj]
  have hm : charges (clearAt i f) = (s.erase i).val.map f := by
    unfold charges
    rw [he]
    apply Multiset.map_congr rfl
    intro j hj
    change j ∈ s.erase i at hj
    simp [clearAt, (Finset.mem_erase.mp hj).1]
  rw [hm, Finset.erase_val]
  apply (Multiset.cons_inj_right n).mp
  calc
    _ = Multiset.map f (i ::ₘ s.val.erase i) := by rw [Multiset.map_cons, hi']
    _ = _ := by rw [Multiset.cons_erase hi, h]

private noncomputable def mass (w : L → ℝ) : ℝ := ∑ l, w l

private noncomputable def cost (d : L → Fin a → ℕ) (v : ℕ) (j : Fin a)
    (w : L → ℝ) : ℝ := ∑ l, w l * ((d l j : ℝ) / (v : ℝ))

private noncomputable def potential (p x c : ℝ) : ℝ :=
  x ^ p / p - x ^ (p - 1) * c

private def moves (d : L → Fin a → ℕ) (v : ℕ) (p : ℝ)
    (w : Finset L → L → ℝ) : Prop :=
  ∀ A B : Finset L, B ⊆ A → mass (w B) ≤ mass (w A) ∧
    ∀ j, (∀ l ∈ A, l ∉ B → 0 < d l j) →
      potential p (mass (w B)) (cost d v j (w B)) ≤
        potential p (mass (w A)) (cost d v j (w A))

private def treeLaw (d : L → Fin a → ℕ) (v : ℕ) (qs : List ℕ) (p : ℝ)
    (w : Finset L → L → ℝ) : Prop :=
  (∀ A : Finset L, (∀ l, 0 ≤ w A l) ∧ (∀ l, 0 < w A l → l ∈ A) ∧
    mass (w A) ≤ 1 ∧
    (∀ l ∈ A, charges (d l) = (qs : Multiset ℕ) →
      (a : ℝ) ^ (-((qs.sum : ℝ) / (v : ℝ))) ≤ mass (w A))) ∧
  moves d v p w

private lemma mass_nonneg {w : L → ℝ} (h : ∀ l, 0 ≤ w l) : 0 ≤ mass w :=
  Finset.sum_nonneg fun l _ => h l

private lemma cost_nonneg (d : L → Fin a → ℕ) (v : ℕ) (j : Fin a) {w : L → ℝ}
    (h : ∀ l, 0 ≤ w l) : 0 ≤ cost d v j w :=
  Finset.sum_nonneg fun l _ =>
    mul_nonneg (h l) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private lemma cost_zero (d : L → Fin a → ℕ) (v : ℕ) (j : Fin a) {w : L → ℝ}
    (h : ∀ l, 0 ≤ w l) (hm : mass w = 0) : cost d v j w = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := w) (fun l _ => h l)).mp hm
  exact Finset.sum_eq_zero fun l hl => by rw [hz l hl, zero_mul]

-- At depth zero choose one witness whenever one exists.
private lemma leaf (d : L → Fin a → ℕ) (v : ℕ) (p : ℝ) :
    ∃ w, treeLaw d v [] p w := by
  classical
  let enabled (A : Finset L) := ∃ l ∈ A, charges (d l) = 0
  let w (A : Finset L) (l : L) : ℝ :=
    if h : enabled A then (if l = h.choose then 1 else 0) else 0
  have nn (A : Finset L) (l : L) : 0 ≤ w A l := by
    by_cases h : enabled A
    · by_cases he : l = h.choose <;> simp [w, h, he]
    · simp [w, h]
  have supp (A : Finset L) (l : L) (hl : 0 < w A l) :
      l ∈ A ∧ charges (d l) = 0 := by
    by_cases h : enabled A
    · by_cases he : l = h.choose
      · exact he.symm ▸ h.choose_spec
      · simp [w, h, he] at hl
    · simp [w, h] at hl
  have mc (A : Finset L) : mass (w A) = if enabled A then 1 else 0 := by
    by_cases h : enabled A <;> simp [mass, w, h]
  have cc (A : Finset L) (j : Fin a) : cost d v j (w A) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    rcases (nn A l).eq_or_lt with he | hl
    · rw [← he, zero_mul]
    · rw [charges_nil (supp A l hl).2 j, Nat.cast_zero, zero_div, mul_zero]
  refine ⟨w, ?_, ?_⟩
  · intro A
    refine ⟨nn A, fun l hl => (supp A l hl).1, ?_, ?_⟩
    · rw [mc]
      split <;> simp
    · intro l hl h
      have hen : enabled A := ⟨l, hl, h⟩
      simp [mc, hen]
  · intro A B hsub
    have up : enabled B → enabled A := by
      rintro ⟨l, hl, he⟩
      exact ⟨l, hsub hl, he⟩
    constructor
    · by_cases hb : enabled B
      · simp [mc, hb, up hb]
      · rw [mc B, ite_eq_right hb]
        exact mass_nonneg (nn A)
    · intro j hj
      have eq : enabled A ↔ enabled B := by
        refine ⟨?_, up⟩
        rintro ⟨l, hl, he⟩
        refine ⟨l, ?_, he⟩
        by_contra hn
        exact (hj l hl hn).ne' (charges_nil he j)
      have em : mass (w A) = mass (w B) := by simp [mc, eq]
      rw [cc, cc, em]

-- A branch indexed by j restores the j-cost removed in recursion.
-- Every positive term has this same cost, so its q-potential is zero.
private lemma fixed_charge (d : L → Fin a → ℕ) (v n : ℕ) (j : Fin a)
    (w : L → ℝ) (nn : ∀ l, 0 ≤ w l) (he : ∀ l, 0 < w l → d l j = n)
    {q : ℝ} (hq : 1 ≤ q) (inv : 1 / q = (n : ℝ) / v) :
    potential q (mass w) (cost d v j w) = 0 := by
  have cc : cost d v j w = mass w / q := by
    unfold cost mass
    rw [← mul_one_div (∑ l, w l) q, inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rcases (nn l).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [he l h]
  have hp : 0 < q := zero_lt_one.trans_le hq
  unfold potential
  rw [cc, ← mul_div_assoc, ← Real.rpow_add_one' (mass_nonneg nn)
    (show q - 1 + 1 ≠ 0 by rw [sub_add_cancel]; exact hp.ne'),
    sub_add_cancel, sub_self]

private def restrictAt (d : L → Fin a → ℕ) (n : ℕ) (i : Fin a)
    (A : Finset L) : Finset L := A.filter fun l => d l i = n

private lemma branch_moves (d : L → Fin a → ℕ) (v n : ℕ) (i : Fin a)
    {q : ℝ} (hq : 1 ≤ q) (inv : 1 / q = (n : ℝ) / v)
    {qs : List ℕ} {w : Finset L → L → ℝ}
    (h : treeLaw (fun l => clearAt i (d l)) v qs q w) :
    moves d v q (fun A => w (restrictAt d n i A)) := by
  intro A B hsub
  have hs : restrictAt d n i B ⊆ restrictAt d n i A :=
    Finset.filter_subset_filter _ hsub
  obtain ⟨hm, hcmp⟩ := h.2 _ _ hs
  refine ⟨hm, ?_⟩
  intro j hj
  by_cases he : j = i
  · subst j
    have zero (X : Finset L) :
        potential q (mass (w (restrictAt d n i X)))
          (cost d v i (w (restrictAt d n i X))) = 0 :=
      fixed_charge d v n i _ (h.1 _).1
        (fun l hl => (Finset.mem_filter.mp ((h.1 _).2.1 l hl)).2) hq inv
    rw [zero B, zero A]
  · have eq (x : L → ℝ) :
        cost (fun l => clearAt i (d l)) v j x = cost d v j x := by
      simp [cost, clearAt, he]
    rw [← eq, ← eq (w (restrictAt d n i A))]
    apply hcmp j
    intro l hl hnot
    obtain ⟨hla, hlc⟩ := Finset.mem_filter.mp hl
    change 0 < clearAt i (d l) j
    rw [clearAt, ite_eq_right he]
    exact hj l hla (fun hb => hnot (Finset.mem_filter.mpr ⟨hb, hlc⟩))

private noncomputable def mix (u : Fin a → ℝ) (x : Fin a → L → ℝ)
    (l : L) : ℝ := ∑ i, u i * x i l

private lemma mix_mass (u : Fin a → ℝ) (x : Fin a → L → ℝ) :
    mass (mix u x) = ∑ i, u i * mass (x i) := by
  unfold mass mix
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private lemma mix_cost (d : L → Fin a → ℕ) (v : ℕ) (j : Fin a)
    (u : Fin a → ℝ) (x : Fin a → L → ℝ) :
    cost d v j (mix u x) = ∑ i, u i * cost d v j (x i) := by
  unfold cost mix
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype L] in
private lemma mix_supported {A : Finset L} {u : Fin a → ℝ} {x : Fin a → L → ℝ}
    (hx : ∀ i l, 0 ≤ x i l)
    (hs : ∀ i l, 0 < x i l → l ∈ A) (l : L) (hl : 0 < mix u x l) : l ∈ A := by
  by_contra hn
  have hz : mix u x l = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h : x i l = 0 := le_antisymm (le_of_not_gt fun h => hn (hs i l h)) (hx i l)
    rw [h, mul_zero]
  exact hl.ne' hz

-- Combine all the branch weights. The power-mean identity transports the
-- comparison at q, then the two-point inequality lowers the exponent to p.
private lemma combine (mean : T_power_mean) (lower : T_power_potential)
    (ha : 1 ≤ a) (d : L → Fin a → ℕ) (v n : ℕ) (qs : List ℕ)
    (p q : ℝ) (hp : 1 ≤ p) (hpq : p ≤ q) (inv : 1 / q = (n : ℝ) / v)
    (x : Finset L → Fin a → L → ℝ)
    (nn : ∀ A i l, 0 ≤ x A i l)
    (supp : ∀ A i l, 0 < x A i l → l ∈ A)
    (unit : ∀ A i, mass (x A i) ≤ 1)
    (path : ∀ A l, l ∈ A → charges (d l) = (↑(n :: qs) : Multiset ℕ) →
      ∃ i, (a : ℝ) ^ (-((qs.sum : ℝ) / (v : ℝ))) ≤ mass (x A i))
    (mv : ∀ i, moves d v q (fun A => x A i)) :
    ∃ w, treeLaw d v (n :: qs) p w := by
  let f (A : Finset L) (i : Fin a) := mass (x A i)
  let M (A : Finset L) := ((∑ i, (f A i) ^ q) / (a : ℝ)) ^ (1 / q)
  let u (A : Finset L) (i : Fin a) :=
    (M A) ^ (1 - q) * (f A i) ^ (q - 1) / (a : ℝ)
  let w (A : Finset L) := mix (u A) (x A)
  have fnn (A : Finset L) (i : Fin a) : 0 ≤ f A i := mass_nonneg (nn A i)
  unfold T_power_mean at mean
  have step (A : Finset L) := mean a ha q (hp.trans hpq) (f A) (fnn A) (unit A)
  have wnn (A : Finset L) (l : L) : 0 ≤ w A l :=
    Finset.sum_nonneg fun i _ => mul_nonneg ((step A).2.2.1 i) (nn A i l)
  have wm (A : Finset L) : mass (w A) = M A :=
    (mix_mass (u A) (x A)).trans (step A).2.2.2.1
  have identity (A : Finset L) (j : Fin a) :
      potential q (mass (w A)) (cost d v j (w A)) =
        (∑ i, potential q (f A i) (cost d v j (x A i))) / (a : ℝ) := by
    rw [wm]
    unfold w
    rw [mix_cost]
    exact (step A).2.2.2.2.2.2 (fun i => cost d v j (x A i))
      (fun i => cost_zero d v j (nn A i))
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  refine ⟨w, ?_, ?_⟩
  · intro A
    refine ⟨wnn A, mix_supported (u := u A) (nn A) (supp A), ?_, ?_⟩
    · rw [wm]
      exact (step A).2.1
    · intro l hl h
      obtain ⟨i, hi⟩ := path A l hl h
      rw [wm]
      calc
        _ = (a : ℝ) ^ (-((qs.sum : ℝ) / v)) * (a : ℝ) ^ (-(1 / q)) := by
          rw [← Real.rpow_add ha', inv, List.sum_cons, Nat.cast_add,
            add_div, add_comm ((n : ℝ) / v), neg_add]
        _ ≤ f A i * (a : ℝ) ^ (-(1 / q)) :=
          mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg ha'.le _)
        _ ≤ M A := (step A).2.2.2.2.1 i
  · intro A B hsub
    have mono : mass (w B) ≤ mass (w A) := by
      rw [wm, wm]
      exact (step A).2.2.2.2.2.1 (f B) (fnn B) (fun i => (mv i A B hsub).1)
    refine ⟨mono, ?_⟩
    intro j hj
    have cmp : potential q (mass (w B)) (cost d v j (w B)) ≤
        potential q (mass (w A)) (cost d v j (w A)) := by
      rw [identity, identity]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => (mv i A B hsub).2 j hj) ha'.le
    unfold T_power_potential at lower
    exact lower p q _ _ _ _ hp hpq (mass_nonneg (wnn B)) mono
      (cost_nonneg d v j (wnn B)) (cost_zero d v j (wnn B))
      (cost_zero d v j (wnn A)) cmp

private lemma buildTree (mean : T_power_mean) (lower : T_power_potential)
    (ha : 1 ≤ a) (d : L → Fin a → ℕ) (qs : List ℕ) (p : ℝ)
    (order : qs.Pairwise (· ≥ ·)) (bounds : ∀ n ∈ qs, 1 ≤ n ∧ n ≤ v)
    (hp : 1 ≤ p) (limit : ∀ n ∈ qs, p * (n : ℝ) ≤ v) :
    ∃ w, treeLaw d v qs p w := by
  induction qs generalizing d p with
  | nil => exact leaf d v p
  | cons n qs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp order
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (bounds n (List.mem_cons_self ..)).1
    let q := (v : ℝ) / (n : ℝ)
    have hpq : p ≤ q := (le_div_iff₀ hn).mpr (limit n (List.mem_cons_self ..))
    have hq := hp.trans hpq
    have inv : 1 / q = (n : ℝ) / v := one_div_div _ _
    have hnext : ∀ m ∈ qs, q * (m : ℝ) ≤ v := by
      intro m hm
      calc
        _ ≤ q * (n : ℝ) := mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (hhead m hm)) (zero_le_one.trans hq)
        _ = _ := div_mul_cancel₀ _ hn.ne'
    have child (i : Fin a) := ih (fun l => clearAt i (d l)) q htail
      (fun m hm => bounds m (List.mem_cons_of_mem n hm)) hq hnext
    let y (i : Fin a) := (child i).choose
    have hy (i : Fin a) : treeLaw (fun l => clearAt i (d l)) v qs q (y i) :=
      (child i).choose_spec
    let x (A : Finset L) (i : Fin a) := y i (restrictAt d n i A)
    refine combine mean lower ha d v n qs p q hp hpq inv x
      (fun A i => ((hy i).1 (restrictAt d n i A)).1) ?_
      (fun A i => ((hy i).1 (restrictAt d n i A)).2.2.1) ?_
      (fun i => branch_moves d v n i hq inv (hy i))
    · intro A i l hl
      exact (Finset.mem_filter.mp (((hy i).1 (restrictAt d n i A)).2.1 l hl)).1
    · intro A l hl h
      obtain ⟨i, hi, he⟩ := charges_cons h
      exact ⟨i, ((hy i).1 (restrictAt d n i A)).2.2.2 l
        (Finset.mem_filter.mpr ⟨hl, hi⟩) he⟩

/-- Induct on the count list, zeroing the selected coordinate and filtering
the available set in each child. The child comparison uses the hnext power
exponent and is transported through the mean, including zero-mass nodes. -/
theorem S_charge_tree_v1 (mean : T_power_mean) (lower : T_power_potential) :
    T_charge_tree := by
  unfold T_charge_tree
  intro L inst a v ha _hv d qs p order bounds hp limit
  exact buildTree mean lower ha d qs p order bounds hp limit

end ProtectiveWithdrawal.Cards
