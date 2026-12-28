/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Analysis.Convex.Extreme

set_option autoImplicit false

/-! Main statements for the finite-dimensional case of Problem 10.5 of Kim, Lee, Martín and
Merí, arXiv:1604.06198v1: a nonzero finite-dimensional real normed space with numerical index
zero and second numerical index one has a norm that comes from an inner product.

The definitions follow the source document's Definitions section: states, the numerical radius,
the zero-numerical-radius operators `Z(X)`, the numerical index, and the second numerical index
as an infimum of `v(T) / dist(T, Z(X))` over `T ∉ Z(X)`. A finite-dimensional real normed space is
complete, so it is a Banach space. -/

@[expose] public noncomputable section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A state `(x, f)`: a unit vector and a unit functional with `f x = 1`. -/
def IsState (x : X) (f : StrongDual ℝ X) : Prop :=
  ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ f x = 1

/-- The numerical radius `v(T) = sup { |f (T x)| : (x, f) a state }`. -/
def numericalRadius (T : X →L[ℝ] X) : ℝ :=
  sSup {r : ℝ | ∃ (x : X) (f : StrongDual ℝ X), IsState x f ∧ r = |f (T x)|}

/-- `Z(X)`, the operators of numerical radius zero. -/
def skewHermitian (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (X →L[ℝ] X) :=
  {S | numericalRadius S = 0}

/-- The numerical index `n(X) = inf { v(T) : ‖T‖ = 1 }`. -/
def numericalIndex (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  sInf {r : ℝ | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ r = numericalRadius T}

/-- The second numerical index `n'(X) = inf { v(T) / dist(T, Z(X)) : T ∉ Z(X) }`. -/
def secondNumericalIndex (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  sInf {r : ℝ | ∃ T : X →L[ℝ] X, T ∉ skewHermitian X ∧
    r = numericalRadius T / Metric.infDist T (skewHermitian X)}

/-- The norm comes from an inner product: `‖x‖ ^ 2 = B x x` for a symmetric bilinear form `B`. -/
def NormFromInnerProduct (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ B : LinearMap.BilinForm ℝ X, (∀ x y, B x y = B y x) ∧ ∀ x, ‖x‖ ^ 2 = B x x

/-- Always `v(T) ≤ dist(T, Z(X))`. -/
theorem numericalRadius_le_infDist (T : X →L[ℝ] X) :
    numericalRadius T ≤ Metric.infDist T (skewHermitian X) := by
  sorry

/-- On a nonzero finite-dimensional real normed space, `n(X) = 0` exactly when `Z(X) ≠ {0}`. -/
theorem numericalIndex_eq_zero_iff [FiniteDimensional ℝ X] [Nontrivial X] :
    numericalIndex X = 0 ↔ skewHermitian X ≠ {0} := by
  sorry

/-- On a nonzero real normed space, `n'(X) = 1` exactly when `v(T) = dist(T, Z(X))` for every
operator `T`. -/
theorem secondNumericalIndex_eq_one_iff [Nontrivial X] :
    secondNumericalIndex X = 1 ↔
      ∀ T : X →L[ℝ] X, numericalRadius T = Metric.infDist T (skewHermitian X) := by
  sorry

/-- KLMM Problem 10.5 in finite dimensions: a nonzero finite-dimensional real normed space with
`n(X) = 0` and `n'(X) = 1` has a norm that comes from an inner product. -/
theorem normFromInnerProduct_of_numericalIndex_eq_zero [FiniteDimensional ℝ X] [Nontrivial X]
    (h0 : numericalIndex X = 0) (h1 : secondNumericalIndex X = 1) :
    NormFromInnerProduct X := by
  sorry

/-- Remark 13 (critical values at extreme points) in a finite-dimensional real normed space.
If `n'(X) = 1`, `x` is extreme in `B`, `f` is extreme in `B*`, and the linear isometry `g`
satisfies `f (S (g x)) = 0` for every `S ∈ Z(X)`, then `f (g x) = ±1`. -/
theorem apply_eq_one_or_of_forall_skewHermitian [FiniteDimensional ℝ X]
    (h1 : secondNumericalIndex X = 1) {x : X}
    (hx : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) {f : StrongDual ℝ X}
    (hf : f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) {g : X →L[ℝ] X}
    (hg : ∀ y, ‖g y‖ = ‖y‖) (hcrit : ∀ S ∈ skewHermitian X, f (S (g x)) = 0) :
    f (g x) = 1 ∨ f (g x) = -1 := by
  sorry

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
