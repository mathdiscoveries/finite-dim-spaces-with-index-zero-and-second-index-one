/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Isometry
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Extreme
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Extreme-pair orbit attainment (claim (A)) in a nonzero finite-dimensional real normed
space with `n'(X) = 1`. For every `x` extreme in the unit ball `B` and `f` extreme in the dual
ball `B*`, some linear isometry `g` satisfies `f (g x) = ±1`.

Take `g` maximizing `f (g x)` over the compact set `Iso(X)`. For `S ∈ Z(X)` the curve
`t ↦ e^{tS} g` stays in `Iso(X)`, so `t ↦ f (e^{tS} g x)` has a local maximum at `0` and its
derivative `f (S g x)` vanishes: `g x ⊗ f ∈ Z(X)^⊥`. It is also in `B_π`, so by the dual form it
lies in `aconv(St) = conv(St ∪ -St)`; being extreme in `B_π` (`g x` is extreme in `B`, as `g` is
a linear isometry onto `X`), it lies in `St ∪ -St`, and its value at the identity, `f (g x)`,
is `±1`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

open Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A linear isometry of a finite-dimensional space maps extreme points of the unit ball to
extreme points. -/
theorem apply_mem_extremePoints_of_mem_isometries [FiniteDimensional ℝ X] {g : X →L[ℝ] X}
    (hg : g ∈ isometries X) {x : X}
    (hx : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    g x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  have hinj : Function.Injective g := fun a b h => by
    have e : ‖a - b‖ = 0 := by rw [← hg (a - b), map_sub, h, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp e)
  have hsurj : Function.Surjective g :=
    (LinearMap.injective_iff_surjective (f := (g : X →ₗ[ℝ] X))).mp hinj
  have hball : ∀ a : X, g a ∈ Metric.closedBall (0 : X) 1 → a ∈ Metric.closedBall (0 : X) 1 :=
    fun a ha => by
      rw [mem_closedBall_zero_iff, ← hg a]
      exact mem_closedBall_zero_iff.mp ha
  refine ⟨by rw [mem_closedBall_zero_iff, hg]; exact mem_closedBall_zero_iff.mp hx.1,
    fun a ha b hb hab => ?_⟩
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  obtain ⟨s, t, hs, ht, hst, he⟩ := hab
  have hx' : x ∈ openSegment ℝ a' b' :=
    ⟨s, t, hs, ht, hst, hinj (by rw [map_add, map_smul, map_smul]; exact he)⟩
  rw [hx.2 (hball a' ha) (hball b' hb) hx']

/-- At a maximum of `f (g x)` over `Iso(X)`, `f (S g x) = 0` for every `S ∈ Z(X)`. -/
theorem apply_apply_eq_zero_of_isMaxOn [FiniteDimensional ℝ X] {x : X} {f : StrongDual ℝ X}
    {g : X →L[ℝ] X} (hg : g ∈ isometries X)
    (hmax : IsMaxOn (fun h : X →L[ℝ] X => f (h x)) (isometries X) g) {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) : f (S (g x)) = 0 := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  let L : (X →L[ℝ] X) →L[ℝ] ℝ :=
    (f.comp (ContinuousLinearMap.apply ℝ X x)).comp
      ((ContinuousLinearMap.mul ℝ (X →L[ℝ] X)).flip g)
  have hL : ∀ B : X →L[ℝ] X, L B = f ((B * g) x) := fun _ => rfl
  have hd := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) L.hasFDerivAt
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) S 0)
  have hloc : IsLocalMax (L ∘ fun t : ℝ => NormedSpace.exp (t • S)) 0 :=
    Filter.Eventually.of_forall fun t => by
      have hmem : NormedSpace.exp (t • S) * g ∈ isometries X :=
        mul_mem_isometries (exp_mem_isometries (smul_mem_skewHermitian t hS)) hg
      have h1 : f ((NormedSpace.exp (t • S) * g) x) ≤ f (g x) := hmax hmem
      simp only [Function.comp_apply, hL, zero_smul, NormedSpace.exp_zero, one_mul]
      exact h1
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [hL, zero_smul, NormedSpace.exp_zero, one_mul, ContinuousLinearMap.mul_apply] at h0
  exact h0

/-- **Claim (A).** In a nonzero finite-dimensional real normed space with `n'(X) = 1`,
if `x` is extreme in `B` and `f` extreme in `B*`, then some linear isometry `g` satisfies
`f (g x) = 1` or `f (g x) = -1`. -/
theorem exists_mem_isometries_apply_eq_one_or [FiniteDimensional ℝ X] [Nontrivial X]
    (hv : secondNumericalIndex X = 1) {x : X}
    (hx : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) {f : StrongDual ℝ X}
    (hf : f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :
    ∃ g ∈ isometries X, f (g x) = 1 ∨ f (g x) = -1 := by
  have hcont : ContinuousOn (fun h : X →L[ℝ] X => f (h x)) (isometries X) :=
    (f.continuous.comp (continuous_id.clm_apply continuous_const)).continuousOn
  obtain ⟨g, hg, hmax⟩ :=
    isCompact_isometries.exists_isMaxOn ⟨1, one_mem_isometries⟩ hcont
  refine ⟨g, hg, ?_⟩
  have hext := tensor_mem_extremePoints_projBall
    (apply_mem_extremePoints_of_mem_isometries hg hx) hf
  have hz : tensor (g x) f ∈ skewAnnihilator X := fun S hS => by
    rw [tensor_apply]
    exact apply_apply_eq_zero_of_isMaxOn hg hmax hS
  have hmem : tensor (g x) f ∈ absConvStates X := by
    rw [← (secondNumericalIndex_eq_one_iff_dualForm).mp hv]
    exact ⟨hext.1, hz⟩
  have hext' : tensor (g x) f ∈ (absConvStates X).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset
      (absConvStates_subset.trans Set.inter_subset_left) ⟨hmem, hext⟩
  have hin := extremePoints_convexHull_subset (A := stateTensors X ∪ -stateTensors X) hext'
  have hval : f (g x) = tensor (g x) f 1 := by
    rw [tensor_apply, ContinuousLinearMap.one_apply]
  rcases hin with ⟨z, k, hzk, he⟩ | hneg
  · left
    rw [hval, he, tensor_apply, ContinuousLinearMap.one_apply]
    exact hzk.2.2
  · right
    obtain ⟨z, k, hzk, he⟩ := Set.mem_neg.mp hneg
    have e : tensor (g x) f = -tensor z k := by rw [← he, neg_neg]
    rw [hval, e, ContinuousLinearMap.neg_apply, tensor_apply, ContinuousLinearMap.one_apply,
      hzk.2.2]

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
