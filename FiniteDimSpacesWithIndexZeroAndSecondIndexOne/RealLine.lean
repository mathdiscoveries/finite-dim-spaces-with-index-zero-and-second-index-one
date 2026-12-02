/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Convex.Extreme

/-! Linear maps of the real line, used by the Sanity tests: a map `T : ℝ →L[ℝ] ℝ` is
multiplication by its slope `T 1`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

theorem real_apply (T : ℝ →L[ℝ] ℝ) (x : ℝ) : T x = x * T 1 := by
  have e := T.map_smul x 1
  rwa [smul_eq_mul, smul_eq_mul, mul_one] at e

theorem norm_real (T : ℝ →L[ℝ] ℝ) : ‖T‖ = |T 1| := by
  refine le_antisymm (T.opNorm_le_bound (abs_nonneg _) fun y => ?_) ?_
  · rw [real_apply T y, norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
  · have e := T.le_opNorm 1
    rwa [norm_one, mul_one, Real.norm_eq_abs] at e

theorem real_eq_zero_iff (T : ℝ →L[ℝ] ℝ) : T = 0 ↔ T 1 = 0 := by
  constructor
  · rintro rfl
    exact ContinuousLinearMap.zero_apply 1
  · intro h
    exact ContinuousLinearMap.ext fun x => by
      rw [real_apply T x, h, mul_zero, ContinuousLinearMap.zero_apply]

/-- `1` is an extreme point of the closed unit ball of `ℝ`. -/
theorem one_mem_extremePoints_closedBall :
    (1 : ℝ) ∈ (Metric.closedBall (0 : ℝ) 1).extremePoints ℝ := by
  refine ⟨by simp, fun a ha b hb hab => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at ha hb
  obtain ⟨s, t, hs, ht, hst, he⟩ := hab
  rw [smul_eq_mul, smul_eq_mul] at he
  have h2 : 0 ≤ s * (1 - a) := mul_nonneg hs.le (by linarith)
  have h3 : 0 ≤ t * (1 - b) := mul_nonneg ht.le (by linarith)
  have h4 : s * (1 - a) = 0 := by linarith
  rcases mul_eq_zero.mp h4 with h | h
  · linarith
  · linarith

/-- The identity is an extreme point of the closed unit ball of the dual of `ℝ`. -/
theorem id_mem_extremePoints_closedBall :
    ContinuousLinearMap.id ℝ ℝ ∈
      (Metric.closedBall (0 : StrongDual ℝ ℝ) 1).extremePoints ℝ := by
  refine ⟨mem_closedBall_zero_iff.mpr ContinuousLinearMap.norm_id.le,
    fun a ha b hb hab => ?_⟩
  rw [mem_closedBall_zero_iff, norm_real, abs_le] at ha hb
  obtain ⟨s, t, hs, ht, hst, he⟩ := hab
  have he1 : s * a 1 + t * b 1 = 1 := by
    have e := congrArg (fun T : StrongDual ℝ ℝ => T 1) he
    simpa using e
  have h2 : 0 ≤ s * (1 - a 1) := mul_nonneg hs.le (by linarith)
  have h3 : 0 ≤ t * (1 - b 1) := mul_nonneg ht.le (by linarith)
  have h4 : s * (1 - a 1) = 0 := by linarith
  have ha1 : a 1 = 1 := by
    rcases mul_eq_zero.mp h4 with h | h
    · linarith
    · linarith
  exact ContinuousLinearMap.ext fun y => by
    rw [real_apply a y, ha1, mul_one, ContinuousLinearMap.id_apply]

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
