/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.DualForm
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! Extreme rank-one tensors in a nonzero finite-dimensional real normed space `X`.
For `x` extreme in its unit ball `B` and `f` extreme in the dual unit ball `B*`, the functional
`x ⊗ f` is extreme in `B_π`.

If `x ⊗ f = Σ λᵢ xᵢ ⊗ fᵢ` (a convex combination, `‖xᵢ‖, ‖fᵢ‖ ≤ 1`), pick `y ∈ B` with
`f y = 1`; testing on the operators `z ↦ ψ z • y` gives `x = Σ λᵢ fᵢ(y) xᵢ`, so
`fᵢ(y) xᵢ = x` whenever `λᵢ > 0`, hence `fᵢ(y) = ±1`; testing on `z ↦ φ z • w` with
`φ x = 1` gives `f = Σ λᵢ fᵢ(y) fᵢ`, so `fᵢ(y) fᵢ = f`, and `xᵢ ⊗ fᵢ = x ⊗ f`. -/

public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An extreme point of a convex set that is a convex combination of points of the set equals
every point carrying positive weight. -/
theorem eq_of_mem_extremePoints_of_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hA : Convex ℝ A) {x : E} (hx : x ∈ A.extremePoints ℝ) {ι : Type*} (t : Finset ι)
    (w : ι → ℝ) (z : ι → E) (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1)
    (hz : ∀ i ∈ t, z i ∈ A) (hsum : ∑ i ∈ t, w i • z i = x) :
    ∀ i ∈ t, 0 < w i → z i = x := by
  classical
  intro j hj hwj
  by_contra hne
  have hconv : Convex ℝ (A \ {x}) := (hA.mem_extremePoints_iff_convex_sdiff.mp hx).2
  have hj' : j ∈ t.filter (fun i => z i ≠ x) := Finset.mem_filter.mpr ⟨hj, hne⟩
  have hw0' : ∀ i ∈ t.filter (fun i => z i ≠ x), 0 ≤ w i :=
    fun i hi => hw0 i (Finset.mem_filter.mp hi).1
  have hr : 0 < ∑ i ∈ t.filter (fun i => z i ≠ x), w i :=
    lt_of_lt_of_le hwj (Finset.single_le_sum hw0' hj')
  have hrest : ∑ i ∈ t.filter (fun i => ¬ z i ≠ x), w i • z i =
      (∑ i ∈ t.filter (fun i => ¬ z i ≠ x), w i) • x := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [not_not.mp (Finset.mem_filter.mp hi).2]
  have hsw := Finset.sum_filter_add_sum_filter_not t (fun i => z i ≠ x) w
  have hsz := Finset.sum_filter_add_sum_filter_not t (fun i => z i ≠ x) (fun i => w i • z i)
  rw [hrest, hsum] at hsz
  rw [hw1] at hsw
  have hpart : ∑ i ∈ t.filter (fun i => z i ≠ x), w i • z i =
      (∑ i ∈ t.filter (fun i => z i ≠ x), w i) • x := by
    have e : ∑ i ∈ t.filter (fun i => ¬ z i ≠ x), w i =
        1 - ∑ i ∈ t.filter (fun i => z i ≠ x), w i := by linarith
    rw [e, sub_smul, one_smul] at hsz
    calc ∑ i ∈ t.filter (fun i => z i ≠ x), w i • z i
        = (∑ i ∈ t.filter (fun i => z i ≠ x), w i • z i +
            (x - (∑ i ∈ t.filter (fun i => z i ≠ x), w i) • x)) - x +
            (∑ i ∈ t.filter (fun i => z i ≠ x), w i) • x := by abel
      _ = (∑ i ∈ t.filter (fun i => z i ≠ x), w i) • x := by rw [hsz, sub_self, zero_add]
  have hmem : ∑ i ∈ t.filter (fun i => z i ≠ x),
      ((∑ i ∈ t.filter (fun i => z i ≠ x), w i)⁻¹ * w i) • z i ∈ A \ {x} := by
    refine hconv.sum_mem (fun i hi => mul_nonneg (inv_nonneg.mpr hr.le) (hw0' i hi)) ?_
      fun i hi => ?_
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hr.ne']
    · obtain ⟨hit, hix⟩ := Finset.mem_filter.mp hi
      exact ⟨hz i hit, hix⟩
  have heq : ∑ i ∈ t.filter (fun i => z i ≠ x),
      ((∑ i ∈ t.filter (fun i => z i ≠ x), w i)⁻¹ * w i) • z i = x := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hpart, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [heq] at hmem
  exact hmem.2 rfl

/-- An extreme point of the closed unit ball of a nonzero space is a unit vector. -/
theorem norm_eq_one_of_mem_extremePoints {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {x : V} (hx : x ∈ (Metric.closedBall (0 : V) 1).extremePoints ℝ) :
    ‖x‖ = 1 := by
  have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
  by_contra hne
  have hlt : 0 < 1 - ‖x‖ := sub_pos.mpr (lt_of_le_of_ne hle hne)
  obtain ⟨v, hv⟩ := exists_norm_eq V hlt.le
  have h1 : x + v ∈ Metric.closedBall (0 : V) 1 := mem_closedBall_zero_iff.mpr
    ((norm_add_le x v).trans (by rw [hv]; linarith))
  have h2 : x - v ∈ Metric.closedBall (0 : V) 1 := mem_closedBall_zero_iff.mpr
    ((norm_sub_le x v).trans (by rw [hv]; linarith))
  have hseg : x ∈ openSegment ℝ (x + v) (x - v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
      norm_num⟩
  have e := hx.2 h1 h2 hseg
  have hv0 : v = 0 := by
    have := congrArg (· - x) e
    simpa using this
  rw [hv0, norm_zero] at hv
  linarith

/-- In finite dimension a functional attains its norm on the closed unit ball. -/
theorem exists_norming_vector [FiniteDimensional ℝ X] (f : StrongDual ℝ X) :
    ∃ y : X, ‖y‖ ≤ 1 ∧ f y = ‖f‖ := by
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_dual_le_one f
  obtain ⟨y, hy⟩ := exists_eq_eval Φ
  refine ⟨y, ?_, by rw [← hy f, hΦf]⟩
  obtain ⟨g, hg, hgy⟩ := exists_dual_le_one y
  rw [← hgy, ← hy g]
  calc Φ g ≤ |Φ g| := le_abs_self _
    _ = ‖Φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Φ‖ * ‖g‖ := Φ.le_opNorm g
    _ ≤ 1 * 1 := mul_le_mul hΦ hg (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The core of Step 1: in a convex combination of tensors equal to `x ⊗ f`, every tensor with
positive weight is `x ⊗ f`. -/
theorem tensor_eq_of_sum [FiniteDimensional ℝ X] [Nontrivial X] {x : X} {f : StrongDual ℝ X}
    (hx : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ)
    (hf : f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ)
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (xs : ι → X) (fs : ι → StrongDual ℝ X)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hxs : ∀ i ∈ t, ‖xs i‖ ≤ 1)
    (hfs : ∀ i ∈ t, ‖fs i‖ ≤ 1)
    (hsum : ∑ i ∈ t, w i • tensor (xs i) (fs i) = tensor x f) :
    ∀ i ∈ t, 0 < w i → tensor (xs i) (fs i) = tensor x f := by
  obtain ⟨x0, f0, h0⟩ := exists_state (X := X)
  haveI : Nontrivial (StrongDual ℝ X) := ⟨⟨f0, 0, fun e => by
    have := h0.2.1
    rw [e, norm_zero] at this
    exact zero_ne_one this⟩⟩
  have hx1 : ‖x‖ = 1 := norm_eq_one_of_mem_extremePoints hx
  have hf1 : ‖f‖ = 1 := norm_eq_one_of_mem_extremePoints hf
  obtain ⟨y, hy1, hfy⟩ := exists_norming_vector f
  rw [hf1] at hfy
  obtain ⟨φ, hφ1, hφx⟩ := exists_dual_le_one x
  rw [hx1] at hφx
  have key : ∀ T : X →L[ℝ] X, ∑ i ∈ t, w i * fs i (T (xs i)) = f (T x) := fun T => by
    have h := congrArg (fun u : StrongDual ℝ (X →L[ℝ] X) => u T) hsum
    simpa only [sum_apply, smul_apply, tensor_apply,
      smul_eq_mul] using h
  have hc : ∀ i ∈ t, |fs i y| ≤ 1 := fun i hi => by
    rw [← Real.norm_eq_abs]
    calc ‖fs i y‖ ≤ ‖fs i‖ * ‖y‖ := (fs i).le_opNorm y
      _ ≤ 1 * 1 := mul_le_mul (hfs i hi) hy1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- `x = Σ wᵢ fᵢ(y) xᵢ`
  have h1 : ∑ i ∈ t, w i • (fs i y • xs i) = x := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ψ => ?_
    have e := key (ψ.smulRight y)
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, hfy, mul_one] at e
    rw [map_sum, ← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hxi := eq_of_mem_extremePoints_of_sum (convex_closedBall 0 1) hx t w
    (fun i => fs i y • xs i) hw0 hw1 (fun i hi => mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs]
      calc |fs i y| * ‖xs i‖ ≤ 1 * 1 := mul_le_mul (hc i hi) (hxs i hi) (norm_nonneg _)
            zero_le_one
        _ = 1 := one_mul 1)) h1
  -- for a positive weight, `fᵢ(y)² = 1` and `xᵢ = fᵢ(y) • x`
  have hsq : ∀ i ∈ t, 0 < w i → fs i y * fs i y = 1 := fun i hi hw => by
    have e := congrArg norm (hxi i hi hw)
    rw [norm_smul, Real.norm_eq_abs, hx1] at e
    have h3 : 1 ≤ |fs i y| := by
      calc (1 : ℝ) = |fs i y| * ‖xs i‖ := e.symm
        _ ≤ |fs i y| * 1 := mul_le_mul_of_nonneg_left (hxs i hi) (abs_nonneg _)
        _ = |fs i y| := mul_one _
    rw [← abs_mul_abs_self, le_antisymm (hc i hi) h3, one_mul]
  have hxs_eq : ∀ i ∈ t, 0 < w i → xs i = fs i y • x := fun i hi hw => by
    rw [← hxi i hi hw, smul_smul, hsq i hi hw, one_smul]
  -- `f = Σ wᵢ fᵢ(y) fᵢ`
  have h5 : ∑ i ∈ t, w i • (fs i y • fs i) = f := by
    ext z
    have e := key (φ.smulRight z)
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, hφx, one_mul] at e
    rw [sum_apply, ← e]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rcases (hw0 i hi).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [hxs_eq i hi hpos, map_smul, smul_eq_mul, hφx, mul_one]
  have hfi := eq_of_mem_extremePoints_of_sum (convex_closedBall 0 1) hf t w
    (fun i => fs i y • fs i) hw0 hw1 (fun i hi => mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs]
      calc |fs i y| * ‖fs i‖ ≤ 1 * 1 := mul_le_mul (hc i hi) (hfs i hi) (norm_nonneg _)
            zero_le_one
        _ = 1 := one_mul 1)) h5
  intro i hi hw
  have hsq' := hsq i hi hw
  have hxs' := hxs_eq i hi hw
  have hfi' := hfi i hi hw
  generalize fs i y = c at hsq' hxs' hfi'
  have hfs' : fs i = c • f := by rw [← hfi', smul_smul, hsq', one_smul]
  ext T
  rw [tensor_apply, tensor_apply, hxs', hfs', smul_apply, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq', one_mul]

/-- **Step 1, extreme tensors.** In a nonzero finite-dimensional real normed space, `x ⊗ f` is
extreme in `B_π` when `x` and `f` are extreme in the primal and dual unit balls respectively. -/
theorem tensor_mem_extremePoints_projBall [FiniteDimensional ℝ X] [Nontrivial X] {x : X}
    {f : StrongDual ℝ X} (hx : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ)
    (hf : f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :
    tensor x f ∈ (projBall X).extremePoints ℝ := by
  classical
  refine ⟨subset_convexHull ℝ _ ⟨x, f, mem_closedBall_zero_iff.mp hx.1,
    mem_closedBall_zero_iff.mp hf.1, rfl⟩, fun u1 hu1 u2 hu2 hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hp⟩ := hseg
  rw [projBall, convexHull_eq] at hu1 hu2
  obtain ⟨ι1, t1, w1, z1, hw01, hw11, hz1, hc1⟩ := hu1
  obtain ⟨ι2, t2, w2, z2, hw02, hw12, hz2, hc2⟩ := hu2
  simp only [Finset.centerMass, hw11, hw12, inv_one, one_smul] at hc1 hc2
  have hz1e : ∀ i ∈ t1, ∃ (x' : X) (f' : StrongDual ℝ X),
      ‖x'‖ ≤ 1 ∧ ‖f'‖ ≤ 1 ∧ z1 i = tensor x' f' := hz1
  have hz2e : ∀ j ∈ t2, ∃ (x' : X) (f' : StrongDual ℝ X),
      ‖x'‖ ≤ 1 ∧ ‖f'‖ ≤ 1 ∧ z2 j = tensor x' f' := hz2
  choose! xs1 fs1 hxs1 hfs1 hzt1 using hz1e
  choose! xs2 fs2 hxs2 hfs2 hzt2 using hz2e
  let w : ι1 ⊕ ι2 → ℝ := Sum.elim (fun i => a * w1 i) (fun j => b * w2 j)
  let xs : ι1 ⊕ ι2 → X := Sum.elim xs1 xs2
  let fs : ι1 ⊕ ι2 → StrongDual ℝ X := Sum.elim fs1 fs2
  have hz1' : ∀ i ∈ t1, z1 i = tensor (xs1 i) (fs1 i) := hzt1
  have hz2' : ∀ j ∈ t2, z2 j = tensor (xs2 j) (fs2 j) := hzt2
  have hall := tensor_eq_of_sum hx hf (t1.disjSum t2) w xs fs
    (fun k hk => by
      rcases k with i | j
      · exact mul_nonneg ha.le (hw01 i (Finset.inl_mem_disjSum.mp hk))
      · exact mul_nonneg hb.le (hw02 j (Finset.inr_mem_disjSum.mp hk)))
    (by
      rw [Finset.sum_disjSum]
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hw11, hw12, mul_one, mul_one, hab])
    (fun k hk => by
      rcases k with i | j
      · exact hxs1 i (Finset.inl_mem_disjSum.mp hk)
      · exact hxs2 j (Finset.inr_mem_disjSum.mp hk))
    (fun k hk => by
      rcases k with i | j
      · exact hfs1 i (Finset.inl_mem_disjSum.mp hk)
      · exact hfs2 j (Finset.inr_mem_disjSum.mp hk))
    (by
      rw [Finset.sum_disjSum]
      simp only [w, xs, fs, Sum.elim_inl, Sum.elim_inr, mul_smul]
      rw [← Finset.smul_sum, ← Finset.smul_sum, ← hp, ← hc1, ← hc2]
      congr 2
      · exact Finset.sum_congr rfl fun i hi => by rw [hz1' i hi]
      · exact Finset.sum_congr rfl fun j hj => by rw [hz2' j hj])
  rw [← hc1]
  calc ∑ i ∈ t1, w1 i • z1 i = ∑ i ∈ t1, w1 i • tensor x f := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases (hw01 i hi).eq_or_lt with h0 | hpos
        · rw [← h0, zero_smul, zero_smul]
        · rw [hz1' i hi]
          congr 1
          exact hall (Sum.inl i) (Finset.inl_mem_disjSum.mpr hi) (mul_pos ha hpos)
    _ = tensor x f := by rw [← Finset.sum_smul, hw11, one_smul]

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
