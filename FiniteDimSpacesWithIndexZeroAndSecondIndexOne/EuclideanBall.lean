/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Basic
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Euclidean-ball identification from extreme points, independent of the group action.

Let `Q` be a positive semidefinite symmetric continuous bilinear form on a finite-dimensional
real normed space. If every extreme point of the unit ball `B` has `Q x x = 1`, and every
extreme point of the dual ball is `Q w ·` for some `w` with `Q w w = 1`, then
`‖z‖ ^ 2 = Q z z`: Krein–Milman puts `B` inside the `Q`-ball (`B = conv E`), and the dual ball
inside the `Q`-polar of the `Q`-ball (`B* = conv E*`), so `‖z‖ = sup_{f ∈ B*} f z ≤ |z|_Q`. -/

public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem form_add_smul {Q : X →L[ℝ] X →L[ℝ] ℝ} (hsymm : ∀ x y, Q x y = Q y x) (w z : X)
    (t : ℝ) : Q (w + t • z) (w + t • z) = Q z z * (t * t) + 2 * Q w z * t + Q w w := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  linear_combination t * hsymm z w

/-- Cauchy–Schwarz for a positive semidefinite symmetric form. -/
theorem form_sq_le {Q : X →L[ℝ] X →L[ℝ] ℝ} (hsymm : ∀ x y, Q x y = Q y x)
    (hpos : ∀ x, 0 ≤ Q x x) (w z : X) : Q w z ^ 2 ≤ Q w w * Q z z := by
  have h := discrim_le_zero (a := Q z z) (b := 2 * Q w z) (c := Q w w) fun t => by
    rw [← form_add_smul hsymm w z t]
    exact hpos _
  rw [discrim] at h
  nlinarith [h]

theorem convex_formBall {Q : X →L[ℝ] X →L[ℝ] ℝ} (hsymm : ∀ x y, Q x y = Q y x)
    (hpos : ∀ x, 0 ≤ Q x x) : Convex ℝ {z : X | Q z z ≤ 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  have hxy : Q (a • x + b • y) (a • x + b • y) =
      a ^ 2 * Q x x + 2 * (a * b) * Q x y + b ^ 2 * Q y y := by
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    linear_combination (a * b) * hsymm y x
  rw [hxy]
  have hq : Q x y ≤ 1 := by
    nlinarith [form_sq_le hsymm hpos x y, mul_le_one₀ hx (hpos y) hy]
  have h1 := mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left hy (sq_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * (a * b))
  have hsq : a ^ 2 + 2 * (a * b) + b ^ 2 = (a + b) ^ 2 := by ring
  rw [hab, one_pow] at hsq
  linarith

theorem isClosed_formBall (Q : X →L[ℝ] X →L[ℝ] ℝ) : IsClosed {z : X | Q z z ≤ 1} :=
  isClosed_le (Q.continuous.clm_apply continuous_id') continuous_const

/-- The norm is the form's norm once the extreme points of both balls are on its unit sphere. -/
theorem sq_norm_eq_form_of_extremePoints [FiniteDimensional ℝ X] {Q : X →L[ℝ] X →L[ℝ] ℝ}
    (hsymm : ∀ x y, Q x y = Q y x) (hpos : ∀ x, 0 ≤ Q x x)
    (hE : ∀ x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ, Q x x = 1)
    (hE' : ∀ f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ,
      ∃ w : X, Q w w = 1 ∧ ∀ z, f z = Q w z) (z : X) :
    ‖z‖ ^ 2 = Q z z := by
  have hball : ∀ x : X, ‖x‖ ≤ 1 → Q x x ≤ 1 := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hx
    rw [← closure_convexHull_extremePoints (isCompact_closedBall 0 1) (convex_closedBall 0 1)]
      at hx'
    exact closure_minimal (convexHull_min (fun e he => (hE e he).le)
      (convex_formBall hsymm hpos)) (isClosed_formBall Q) hx'
  have hdual : ∀ f : StrongDual ℝ X, ‖f‖ ≤ 1 → f z ≤ Real.sqrt (Q z z) := by
    intro f hf
    have hf' : f ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := mem_closedBall_zero_iff.mpr hf
    rw [← closure_convexHull_extremePoints (isCompact_closedBall 0 1) (convex_closedBall 0 1)]
      at hf'
    have hsub : (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ⊆
        {g : StrongDual ℝ X | g z ≤ Real.sqrt (Q z z)} := by
      intro g hg
      obtain ⟨w, hw, hgw⟩ := hE' g hg
      show g z ≤ Real.sqrt (Q z z)
      rw [hgw]
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      have h := form_sq_le hsymm hpos w z
      rw [hw, one_mul] at h
      exact h
    have hconv : Convex ℝ {g : StrongDual ℝ X | g z ≤ Real.sqrt (Q z z)} := by
      intro g hg g' hg' a b ha hb hab
      simp only [Set.mem_setOf_eq, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul] at hg hg' ⊢
      have e : a * Real.sqrt (Q z z) + b * Real.sqrt (Q z z) = Real.sqrt (Q z z) := by
        rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hg ha, mul_le_mul_of_nonneg_left hg' hb]
    have hclosed : IsClosed {g : StrongDual ℝ X | g z ≤ Real.sqrt (Q z z)} :=
      isClosed_le (continuous_id'.clm_apply continuous_const) continuous_const
    exact closure_minimal (convexHull_min hsub hconv) hclosed hf'
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : Q z z ≤ ‖z‖ ^ 2 := by
    have hu : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
    have hb := hball _ hu
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at hb
    have hc : 0 < ‖z‖⁻¹ ^ 2 := by positivity
    have hq : ‖z‖⁻¹ ^ 2 * Q z z ≤ ‖z‖⁻¹ ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow, inv_mul_cancel₀ hn.ne', one_pow]
      nlinarith [hb]
    exact le_of_mul_le_mul_left hq hc
  have h2 : ‖z‖ ^ 2 ≤ Q z z := by
    obtain ⟨g, hg1, hgz⟩ := exists_dual_eq_one z hn.ne'
    have h := hdual g hg1.le
    rw [hgz] at h
    have h' := pow_le_pow_left₀ (norm_nonneg z) h 2
    rwa [Real.sq_sqrt (hpos z)] at h'
  exact le_antisymm h2 h1

/-- A symmetric continuous bilinear form whose diagonal is the squared norm. -/
theorem normFromInnerProduct_of_form {Q : X →L[ℝ] X →L[ℝ] ℝ} (hsymm : ∀ x y, Q x y = Q y x)
    (hQ : ∀ z, ‖z‖ ^ 2 = Q z z) : NormFromInnerProduct X :=
  ⟨LinearMap.mk₂ ℝ (fun x y => Q x y) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp), fun x y => hsymm x y, hQ⟩

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
