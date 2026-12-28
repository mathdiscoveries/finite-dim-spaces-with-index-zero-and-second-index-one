/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Isometry
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Rotations on a frequency eigenspace of a skew-Hermitian operator.

Work in a finite-dimensional real normed space with a real-linear operator `S`.
If `S (S v) = -m ^ 2 • v` with `m ≠ 0` then
`e^{tS} v = cos (t m) • v + (sin (t m) / m) • S v`: the right side `c t` solves `c' = S c`, so
`e^{-tS} (c t)` has derivative zero and equals `c 0 = v`. If `S v = 0` then `e^{tS} v = v`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exp_smul_mul_exp_neg_smul [FiniteDimensional ℝ X] (S : X →L[ℝ] X) (t : ℝ) :
    NormedSpace.exp (t • S) * NormedSpace.exp ((-t) • S) = 1 := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ (X →L[ℝ] X)
  rw [← NormedSpace.exp_add_of_commute ((Commute.refl S).smul_left t |>.smul_right (-t)),
    neg_smul, add_neg_cancel, NormedSpace.exp_zero]

/-- If `e^{-tS} (c t)` is constant and equal to `v`, then `e^{tS} v = c t`. -/
theorem exp_smul_apply_of_const [FiniteDimensional ℝ X] (S : X →L[ℝ] X) {c : ℝ → X} {v : X}
    (hc : ∀ t, NormedSpace.exp ((-t) • S) (c t) = v) (t : ℝ) :
    NormedSpace.exp (t • S) v = c t := by
  rw [← hc t, ← ContinuousLinearMap.mul_apply, exp_smul_mul_exp_neg_smul,
    ContinuousLinearMap.one_apply]

/-- `e^{-tS} (c t)` is constant when `c' = S c`. -/
theorem exp_neg_smul_apply_const [FiniteDimensional ℝ X] (S : X →L[ℝ] X) {c : ℝ → X}
    (hc : ∀ t, HasDerivAt c (S (c t)) t) (t : ℝ) :
    NormedSpace.exp ((-t) • S) (c t) = c 0 := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • S))
      ((-1 : ℝ) • (NormedSpace.exp ((-t) • S) * S)) t := fun t =>
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) S (-t)).scomp t (hasDerivAt_neg t)
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • S) (c t)) 0 t := by
    intro t
    have h := (hE t).clm_apply (hc t)
    have e : ((-1 : ℝ) • (NormedSpace.exp ((-t) • S) * S)) (c t) +
        NormedSpace.exp ((-t) • S) (S (c t)) = 0 := by
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, neg_one_smul,
        neg_add_cancel]
    rwa [e] at h
  have hconst := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) t 0
  rw [hconst, neg_zero, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]

/-- **Rotation on a frequency.** If `S (S v) = -m ^ 2 • v` and `m ≠ 0`, then
`e^{tS} v = cos (t m) • v + (sin (t m) / m) • S v`. -/
theorem exp_smul_apply_of_sq [FiniteDimensional ℝ X] {S : X →L[ℝ] X} {m : ℝ} (hm : m ≠ 0)
    {v : X} (hv : S (S v) = -(m ^ 2) • v) (t : ℝ) :
    NormedSpace.exp (t • S) v = Real.cos (t * m) • v + (Real.sin (t * m) / m) • S v := by
  let c : ℝ → X := fun t => Real.cos (t * m) • v + (Real.sin (t * m) / m) • S v
  have hc : ∀ t, HasDerivAt c (S (c t)) t := by
    intro t
    have h1 := ((Real.hasDerivAt_cos (t * m)).comp t (hasDerivAt_mul_const m)).smul_const v
    have h2 := (((Real.hasDerivAt_sin (t * m)).comp t (hasDerivAt_mul_const m)).div_const
      m).smul_const (S v)
    have e : S (c t) = (-Real.sin (t * m) * m) • v + (Real.cos (t * m) * m / m) • S v := by
      simp only [c, map_add, map_smul, hv, smul_smul]
      rw [mul_div_cancel_right₀ _ hm]
      have : Real.sin (t * m) / m * -m ^ 2 = -Real.sin (t * m) * m := by
        field_simp
      rw [this, add_comm]
    rw [e]
    exact h1.add h2
  have h0 : c 0 = v := by simp [c]
  exact exp_smul_apply_of_const S (c := c) (v := v)
    (fun t => by rw [exp_neg_smul_apply_const S hc t, h0]) t

/-- If `S v = 0` then `e^{tS} v = v`. -/
theorem exp_smul_apply_of_eq_zero [FiniteDimensional ℝ X] {S : X →L[ℝ] X} {v : X}
    (hv : S v = 0) (t : ℝ) : NormedSpace.exp (t • S) v = v := by
  have hc : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => v) (S ((fun _ : ℝ => v) t)) t := fun t => by
    rw [hv]
    exact hasDerivAt_const t v
  exact exp_smul_apply_of_const S (fun t => exp_neg_smul_apply_const S hc t) t

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
