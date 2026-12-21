module

public import ProtectiveWithdrawal.Cards.Theorems.T_quiet_tail
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace ProtectiveWithdrawal.Cards

variable {k g : ℕ} {B : ℝ}

-- The odd distances from a fixed holder are 1, 3, ..., 2k-1.
private lemma breakCount (e : PWReader k) :
    (Finset.univ.filter fun i => PWDist e i % 2 = 1).card = k := by
  have hbound (i : PWReader k) : PWDist e i < 2 * k + 1 := by
    unfold PWDist
    split <;> omega
  let F (i : PWReader k) : PWReader k := ⟨PWDist e i, hbound i⟩
  have hinj : Function.Injective (PWDist e) := by
    intro i j h
    apply Fin.ext
    unfold PWDist at h
    split_ifs at h <;> omega
  have hf : Function.Injective F := fun _ _ h => hinj (congrArg Fin.val h)
  refine Eq.trans ?_ (Finset.card_range k)
  refine Finset.card_bij (fun i _ => PWDist e i / 2) ?_ ?_ ?_
  · intro i hi
    have := (Finset.mem_filter.mp hi).2
    have := hbound i
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj h
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    apply hinj
    omega
  · intro j hj
    have := Finset.mem_range.mp hj
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf ⟨2 * j + 1, by omega⟩
    have hd : PWDist e i = 2 * j + 1 := congrArg Fin.val hi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by omega⟩

-- If the total cannot increase, the nominal recovery is used in full.
private lemma peakStep (e : PWReader k) (x y : PWReader k → ℕ)
    (step : ∀ i, y i = x i + k - (if PWDist e i % 2 = 1 then 2 * k + 1 else 0))
    (ht : (∑ i, y i) ≤ ∑ i, x i) :
    (∑ i, y i) = (∑ i, x i) ∧
      ∀ i, y i + (if PWDist e i % 2 = 1 then 2 * k + 1 else 0) = x i + k := by
  let d (i : PWReader k) := if PWDist e i % 2 = 1 then 2 * k + 1 else 0
  have hd : (∑ i, d i) = (2 * k + 1) * k := by
    unfold d
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, breakCount, Nat.mul_comm]
  have hk : (∑ _i : PWReader k, k) = (2 * k + 1) * k := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have le (i : PWReader k) (_hi : i ∈ Finset.univ) : x i + k ≤ y i + d i := by
    rw [step]
    unfold d
    omega
  have eq : (∑ i, (x i + k)) = ∑ i, (y i + d i) := by
    apply le_antisymm (Finset.sum_le_sum le)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hd, hk]
    exact Nat.add_le_add_right ht _
  refine ⟨?_, fun i => ((Finset.sum_eq_sum_iff_of_le le).mp eq i (Finset.mem_univ _)).symm⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hd, hk] at eq
  omega

-- A common input prefix through t-1 fixes the load before the choice at t.
private lemma sameLoad {p : PWPolicy k} (hp : PWCausal p) {a b : PWStream k}
    {X Y : ℕ → PWReader k → ℕ} (hx : PWBoundedLoads (p a) X B)
    (hy : PWBoundedLoads (p b) Y B) (t : ℕ) (h : ∀ s < t, a s = b s) :
    X t = Y t := by
  induction t with
  | zero => exact funext fun i => (hx.1 i).trans (hy.1 i).symm
  | succ t ih =>
    have prev := ih fun s hs => h s (by omega)
    have holder := hp a b t fun s hs => h s (by omega)
    funext i
    rw [hx.2.1, hy.2.1, holder, prev]

private def ready (g : ℕ) (a : PWStream k) (t : ℕ) : Prop :=
  ∀ s < t, a s ≠ none → s + g ≤ t

-- Keep the prefix, allow a single specified choice of input, then silence.
private lemma extendAt {a : PWStream k} (ha : PWLegal g Finset.univ a)
    (t : ℕ) (r : Option (PWReader k)) (hr : r ≠ none → ready g a t) :
    ∃ b : PWStream k, PWLegal g Finset.univ b ∧ (∀ s < t, a s = b s) ∧
      b t = r ∧ ∀ u, t + g ≤ u → ready g b u := by
  let b : PWStream k := fun s => if s < t then a s else if s = t then r else none
  have pre (s) (hs : s < t) : a s = b s := by simp [b, hs]
  have atT : b t = r := by simp [b]
  have last (s) (hs : b s ≠ none) : s ≤ t := by
    apply le_of_not_gt
    intro h
    exact hs (by simp [b, h.ne', not_lt.mpr h.le])
  refine ⟨b, ⟨fun _ _ _ => Finset.mem_univ _, ?_⟩, pre, atT, ?_⟩
  · intro s u hsu hs hu
    have hut := last u hu
    have hst : s < t := by omega
    rw [← pre s hst] at hs
    rcases hut.eq_or_lt with h | h
    · subst u
      rw [atT] at hu
      exact hr hu s hst hs
    · rw [← pre u h] at hu
      exact ha.2 s u hsu hs hu
  · intro u hu s _hs hs
    have := last s hs
    omega

-- A bounded nonempty family of natural totals attains its maximum.
private lemma peakExists {α : Type} (a : α) (X : α → ℕ → PWReader k → ℕ)
    (hb : ∀ b t i, (X b t i : ℝ) ≤ B) :
    ∃ b t, ∀ c u, (∑ i, X c u i) ≤ ∑ i, X b t i := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt B
  let P (m : ℕ) := ∃ b t, (∑ i, X b t i) = m
  let L := ∑ _i : PWReader k, N
  have bound (b t) : (∑ i, X b t i) ≤ L :=
    Finset.sum_le_sum fun i _ => Nat.cast_le.mp ((hb b t i).trans hN.le)
  have hex : P (Nat.findGreatest P L) :=
    Nat.findGreatest_spec (bound a 0) ⟨a, 0, rfl⟩
  obtain ⟨b, t, ht⟩ := hex
  refine ⟨b, t, fun c u => ?_⟩
  rw [ht]
  exact Nat.le_findGreatest (bound c u) ⟨c, u, rfl⟩

/-- Choose a legal history attaining the maximum total. At any later
request opportunity, a request by the owner forces a full break and a
request by the predecessor forces work. Apply both tests also g rounds
after the single request on each comparison path. -/
theorem S_quiet_tail_v1 : T_quiet_tail := by
  classical
  unfold T_quiet_tail
  intro k g A B _hk _hg hA feasible interior exactPath
  obtain ⟨p, hp, success⟩ := feasible
  let Play := {a : PWStream k // PWLegal g Finset.univ a}
  let X (a : Play) := Classical.choose (success a.val a.property).2
  have loads (a : Play) : PWBoundedLoads (p a.val) (X a) B :=
    Classical.choose_spec (success a.val a.property).2
  let peak (a : Play) (t : ℕ) := ∀ (b : Play) u, (∑ i, X b u i) ≤ ∑ i, X a t i
  have stable (a : Play) (t : ℕ) (h : peak a t) :
      (∀ d, peak a (t + d)) ∧ exactPath (fun d => p a.val (t + d)) (fun d => X a (t + d)) := by
    have stays (d : ℕ) : peak a (t + d) := by
      induction d with
      | zero => exact h
      | succ d ih =>
        have eq := (peakStep _ _ _ ((loads a).2.1 (t + d)) (ih a (t + d + 1))).1
        intro b u
        exact (ih b u).trans_eq eq.symm
    refine ⟨stays, fun d => ?_⟩
    exact (peakStep _ _ _ ((loads a).2.1 (t + d)) (stays d a (t + d + 1))).2
  have branch (a : Play) (t : ℕ) (h : peak a t) (r : Option (PWReader k))
      (hr : r ≠ none → ready g a.val t) :
      ∃ b : Play, X b t = X a t ∧ b.val t = r ∧
        peak b t ∧ ∀ u, t + g ≤ u → ready g b.val u := by
    obtain ⟨s, hs, pre, ht, later⟩ := extendAt a.property t r hr
    let b : Play := ⟨s, hs⟩
    have eq : X b t = X a t := (sameLoad hp (loads a) (loads b) t pre).symm
    refine ⟨b, eq, ht, ?_, later⟩
    intro c u
    rw [eq]
    exact h c u
  have ask (a : Play) (t : ℕ) (h : peak a t) (hr : ready g a.val t) (i : PWReader k) :
      ∃ b : Play, X b t = X a t ∧ p b.val t ∈ A i ∧ peak b t ∧ ready g b.val (t + g) := by
    obtain ⟨b, eq, mem, hb, later⟩ := branch a t h (some i) (fun _ => hr)
    exact ⟨b, eq, (success b.val b.property).1 t i mem, hb, later _ le_rfl⟩
  have inside (a : Play) (t : ℕ) (h : peak a t) (hr : ready g a.val t) :
      interior (X a t) := by
    intro i
    constructor
    · obtain ⟨b, eq, mem, hb, _⟩ := ask a t h hr i
      have step := (peakStep _ _ _ ((loads b).2.1 t) (hb b (t + 1))).2 i
      simp only [eq, hA i _ mem, ↓reduceIte] at step
      omega
    · let j : PWReader k := ⟨if i.val = 0 then 2 * k else i.val - 1, by split <;> omega⟩
      obtain ⟨b, eq, mem, _, _⟩ := ask a t h hr j
      have odd := hA j _ mem
      have work : PWDist (p b.val t) i % 2 ≠ 1 := by
        unfold PWDist at odd ⊢
        dsimp only [j] at odd
        split_ifs at odd ⊢ <;> omega
      have bound := (loads b).2.2 (t + 1) i
      simp only [(loads b).2.1, eq, work, ↓reduceIte, Nat.sub_zero] at bound
      exact bound
  let empty : Play := ⟨fun _ => none, fun _ _ _ => Finset.mem_univ _,
    fun _ _ _ hs => (hs rfl).elim⟩
  obtain ⟨a, m, hm⟩ := peakExists empty X (fun b => (loads b).2.2)
  obtain ⟨b, _, _, hb, later⟩ := branch a m hm none (fun hn => (hn rfl).elim)
  let s := m + g
  have start := (stable b m hb).1 g
  obtain ⟨stays, path⟩ := stable b s start
  refine ⟨_, _, path, fun t => inside b (s + t) (stays t) (later _ (Nat.le_add_right s t)), ?_⟩
  intro t i
  obtain ⟨c, eq, mem, hc, hr⟩ := ask b (s + t) (stays t) (later _ (Nat.le_add_right s t)) i
  obtain ⟨keep, response⟩ := stable c (s + t) hc
  exact ⟨fun d => p c.val (s + t + d), fun d => X c (s + t + d), mem, eq, response,
    inside c (s + t + g) (keep g) hr⟩

end ProtectiveWithdrawal.Cards
