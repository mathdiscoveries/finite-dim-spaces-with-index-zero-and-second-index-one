/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.CriticalValue

/-! Remark 13 (critical values): the proof of claim (A) needs the maximality of `g` only to put
`g x ⊗ f` in `Z(X)^⊥`. In a finite-dimensional real normed space with `n'(X) = 1`,
let `x` be extreme in `B` and `f` extreme in `B*`. If a linear isometry `g` satisfies
`f (S (g x)) = 0` for every `S ∈ Z(X)`, then `f (g x) = ±1`.

The statement carries no `Nontrivial` binder: on the zero space `n'(X) = 0`, so `n'(X) = 1`
already rules it out. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On the zero space no operator is outside `Z(X)`, so `n'(X)`, an infimum over the empty
set, is `0`. -/
theorem secondNumericalIndex_eq_zero_of_subsingleton [Subsingleton X] :
    secondNumericalIndex X = 0 := by
  have hs : {r : ℝ | ∃ T : X →L[ℝ] X, T ∉ skewHermitian X ∧
      r = numericalRadius T / Metric.infDist T (skewHermitian X)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r ⟨T, hT, _⟩ => hT ?_
    have hT0 : T = 0 := ContinuousLinearMap.ext fun y => Subsingleton.elim _ _
    rw [hT0]
    exact zero_mem_skewHermitian
  rw [secondNumericalIndex, hs, Real.sInf_empty]

/-- `n'(X) = 1` forces `X ≠ 0`. -/
theorem nontrivial_of_secondNumericalIndex_eq_one (h1 : secondNumericalIndex X = 1) :
    Nontrivial X := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · have := hX
    exact absurd (h1.symm.trans secondNumericalIndex_eq_zero_of_subsingleton) one_ne_zero
  · exact hX

/-- **Remark 13.** In a finite-dimensional real normed space with `n'(X) = 1`, let `x` be
extreme in `B` and `f` extreme in `B*`. If a linear isometry `g` satisfies `f (S (g x)) = 0`
for every `S ∈ Z(X)`, then `f (g x) = ±1`. -/
theorem apply_eq_one_or_of_forall_skewHermitian [FiniteDimensional ℝ X]
    (h1 : secondNumericalIndex X = 1) {x : X}
    (hx : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) {f : StrongDual ℝ X}
    (hf : f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) {g : X →L[ℝ] X}
    (hg : ∀ y, ‖g y‖ = ‖y‖) (hcrit : ∀ S ∈ skewHermitian X, f (S (g x)) = 0) :
    f (g x) = 1 ∨ f (g x) = -1 := by
  have := nontrivial_of_secondNumericalIndex_eq_one h1
  have hgI : g ∈ isometries X := hg
  have hext := tensor_mem_extremePoints_projBall
    (apply_mem_extremePoints_of_mem_isometries hgI hx) hf
  have hz : tensor (g x) f ∈ skewAnnihilator X := fun S hS => by
    rw [tensor_apply]
    exact hcrit S hS
  have hmem : tensor (g x) f ∈ absConvStates X := by
    rw [← (secondNumericalIndex_eq_one_iff_dualForm).mp h1]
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
