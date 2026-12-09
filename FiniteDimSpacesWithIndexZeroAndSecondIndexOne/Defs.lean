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

set_option autoImplicit false

/-! The definitions of `Challenge.lean`, verbatim, for the proved library. `Challenge.lean` itself
is not imported by the proofs. -/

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

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
