/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Hilbert
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.RealLine
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Headline
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.CriticalCertificate

/-! Tests of the Spec definitions. On the real line every quantity is computed from the
definition: `v(T) = |T 1|`, `Z(ℝ) = {0}`, `n(ℝ) = 1` and `n'(ℝ) = 1`, the dimension-one edge
of the source document. On `ℂ` as a real Hilbert space, multiplication by `i` is a nonzero
operator of numerical radius zero, so `n(ℂ) = 0`. `NormFromInnerProduct` holds for every real
inner product space and fails for the sup norm on `ℝ × ℝ`. -/

public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

open scoped InnerProductSpace

/-! ### `IsState` -/

theorem isState_real_one : IsState (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨norm_one, ContinuousLinearMap.norm_id, rfl⟩

theorem not_isState_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : StrongDual ℝ X) : ¬ IsState (0 : X) f := by
  intro h
  have h1 := h.1
  rw [norm_zero] at h1
  exact zero_ne_one h1

/-- Unit norms with pairing `-1` are not a state. -/
theorem not_isState_neg_one : ¬ IsState (-1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h1 : (-1 : ℝ) = 1 := h.2.2
  norm_num at h1

/-- Pairing one without unit norms is not a state. -/
theorem not_isState_rescaled :
    ¬ IsState (2 : ℝ) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h1 := h.1
  norm_num at h1

/-! ### `numericalRadius` -/

/-- On the real line the numerical radius is the absolute value of the slope. -/
theorem numericalRadius_real (T : ℝ →L[ℝ] ℝ) : numericalRadius T = |T 1| := by
  refine le_antisymm (numericalRadius_le_of (abs_nonneg _) fun x f h => ?_) ?_
  · have hx : |x| = 1 := h.1
    have hf := f.le_opNorm (T x)
    rw [h.2.1, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hf
    rwa [real_apply T x, abs_mul, hx, one_mul, ← real_apply T x] at hf
  · have e := le_numericalRadius T isState_real_one
    rwa [ContinuousLinearMap.id_apply] at e

theorem numericalRadius_real_id : numericalRadius (ContinuousLinearMap.id ℝ ℝ) = 1 := by
  rw [numericalRadius_real, ContinuousLinearMap.id_apply, abs_one]

theorem numericalRadius_mulI : numericalRadius mulI = 0 := mulI_mem_skewHermitian

theorem numericalRadius_id_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] : numericalRadius (ContinuousLinearMap.id ℝ X) ≠ 0 := by
  rw [numericalRadius_id]
  exact one_ne_zero

/-- The numerical radius is not the operator norm. -/
theorem numericalRadius_mulI_ne_norm : numericalRadius mulI ≠ ‖mulI‖ := by
  rw [numericalRadius_mulI, norm_mulI]
  exact zero_ne_one

/-! ### `skewHermitian` -/

theorem skewHermitian_real : skewHermitian ℝ = {0} := by
  ext T
  rw [Set.mem_singleton_iff, real_eq_zero_iff, ← abs_eq_zero, ← numericalRadius_real]
  rfl

theorem mulI_mem_skewHermitian' : mulI ∈ skewHermitian ℂ := mulI_mem_skewHermitian

theorem id_notMem_skewHermitian_complex : ContinuousLinearMap.id ℝ ℂ ∉ skewHermitian ℂ :=
  id_notMem_skewHermitian

/-! ### `numericalIndex` -/

/-- The dimension-one edge: `n(ℝ) = 1`. -/
theorem numericalIndex_real : numericalIndex ℝ = 1 := by
  have hs : {r : ℝ | ∃ T : ℝ →L[ℝ] ℝ, ‖T‖ = 1 ∧ r = numericalRadius T} = {1} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, hT, rfl⟩
      rw [numericalRadius_real, ← norm_real, hT]
    · rintro rfl
      exact ⟨ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.norm_id,
        numericalRadius_real_id.symm⟩
  rw [numericalIndex, hs, csInf_singleton]

theorem numericalIndex_real_ne_zero : numericalIndex ℝ ≠ 0 := by
  rw [numericalIndex_real]
  exact one_ne_zero

theorem numericalIndex_complex' : numericalIndex ℂ = 0 := numericalIndex_complex

/-! ### `secondNumericalIndex` -/

/-- On the real line `v(T) = dist(T, Z(ℝ))` for every `T`. -/
theorem numericalRadius_eq_infDist_real (T : ℝ →L[ℝ] ℝ) :
    numericalRadius T = Metric.infDist T (skewHermitian ℝ) := by
  rw [skewHermitian_real, Metric.infDist_singleton, dist_zero_right, numericalRadius_real,
    norm_real]

theorem secondNumericalIndex_real : secondNumericalIndex ℝ = 1 :=
  secondNumericalIndex_eq_one_iff.mpr numericalRadius_eq_infDist_real

/-! ### `NormFromInnerProduct` -/

theorem normFromInnerProduct_of_inner (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : NormFromInnerProduct E :=
  ⟨innerₗ E, fun x y => by
    simp only [innerₗ_apply_apply]
    exact real_inner_comm y x, fun x => by
    simp only [innerₗ_apply_apply]
    exact (real_inner_self_eq_norm_sq x).symm⟩

theorem normFromInnerProduct_complex : NormFromInnerProduct ℂ :=
  normFromInnerProduct_of_inner ℂ

/-- The sup norm on the plane does not come from an inner product. -/
theorem not_normFromInnerProduct_sup : ¬ NormFromInnerProduct (ℝ × ℝ) := by
  rintro ⟨B, -, hn⟩
  have h1 := hn ((1, 0) + (0, 1))
  have h2 := hn ((1, 0) - (0, 1))
  have h3 := hn (1, 0)
  have h4 := hn (0, 1)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2
  have n1 : ‖((1 : ℝ), (0 : ℝ)) + (0, 1)‖ = 1 := by
    show max ‖(1 : ℝ) + 0‖ ‖(0 : ℝ) + 1‖ = 1
    rw [add_zero, zero_add, norm_one, max_self]
  have n2 : ‖((1 : ℝ), (0 : ℝ)) - (0, 1)‖ = 1 := by
    show max ‖(1 : ℝ) - 0‖ ‖(0 : ℝ) - 1‖ = 1
    rw [sub_zero, zero_sub, norm_neg, norm_one, max_self]
  have n3 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
    show max ‖(1 : ℝ)‖ ‖(0 : ℝ)‖ = 1
    rw [norm_one, norm_zero]
    exact max_eq_left zero_le_one
  have n4 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by
    show max ‖(0 : ℝ)‖ ‖(1 : ℝ)‖ = 1
    rw [norm_one, norm_zero]
    exact max_eq_right zero_le_one
  rw [n1] at h1
  rw [n2] at h2
  rw [n3] at h3
  rw [n4] at h4
  linarith

/-! ### Non-vacuity of the Spec equivalences -/

/-- Both sides of `numericalIndex_eq_zero_iff` hold on `ℂ`. -/
theorem numericalIndex_eq_zero_iff_both_true :
    numericalIndex ℂ = 0 ∧ skewHermitian ℂ ≠ {0} :=
  ⟨numericalIndex_complex, skewHermitian_complex_ne⟩

/-- Both sides of `numericalIndex_eq_zero_iff` fail on `ℝ`. -/
theorem numericalIndex_eq_zero_iff_both_false :
    numericalIndex ℝ ≠ 0 ∧ skewHermitian ℝ = {0} :=
  ⟨numericalIndex_real_ne_zero, skewHermitian_real⟩

/-- Both sides of `secondNumericalIndex_eq_one_iff` hold on `ℝ`. -/
theorem secondNumericalIndex_eq_one_iff_both_true :
    secondNumericalIndex ℝ = 1 ∧
      ∀ T : ℝ →L[ℝ] ℝ, numericalRadius T = Metric.infDist T (skewHermitian ℝ) :=
  ⟨secondNumericalIndex_real, numericalRadius_eq_infDist_real⟩

/-! ### Non-vacuity of the headline -/

/-- `ℂ`, as a real space, satisfies every hypothesis of the headline theorem. -/
theorem normFromInnerProduct_of_numericalIndex_eq_zero_hyps_complex :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (_ : Nontrivial X), numericalIndex X = 0 ∧ secondNumericalIndex X = 1 :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, numericalIndex_complex,
    secondNumericalIndex_complex⟩

/-! ### Hypothesis-satisfiability witnesses, in the kernel gate's form `∃ hypotheses, True` -/

/-- `ℂ` and its identity meet every hypothesis of `numericalRadius_le_infDist`. -/
theorem numericalRadius_le_infDist_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : X →L[ℝ] X), True :=
  ⟨ℂ, inferInstance, inferInstance, ContinuousLinearMap.id ℝ ℂ, trivial⟩

/-- `ℂ` meets every hypothesis of `numericalIndex_eq_zero_iff`. -/
theorem numericalIndex_eq_zero_iff_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (_ : Nontrivial X), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩

/-- `ℂ` meets every hypothesis of `secondNumericalIndex_eq_one_iff`. -/
theorem secondNumericalIndex_eq_one_iff_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : Nontrivial X), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, trivial⟩

/-- `ℂ`, as a real space, meets every hypothesis of the headline theorem, `n(ℂ) = 0` and
`n'(ℂ) = 1` included. -/
theorem normFromInnerProduct_of_numericalIndex_eq_zero_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (_ : Nontrivial X) (_ : numericalIndex X = 0) (_ : secondNumericalIndex X = 1), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, numericalIndex_complex,
    secondNumericalIndex_complex, trivial⟩

theorem secondNumericalIndex_complex' : secondNumericalIndex ℂ = 1 := secondNumericalIndex_complex

/-- On the zero space no operator is outside `Z`, so the infimum is over the empty set. -/
theorem secondNumericalIndex_punit : secondNumericalIndex PUnit = 0 := by
  have hs : {r : ℝ | ∃ T : PUnit →L[ℝ] PUnit, T ∉ skewHermitian PUnit ∧
      r = numericalRadius T / Metric.infDist T (skewHermitian PUnit)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r ⟨T, hT, _⟩ => hT ?_
    rw [Subsingleton.elim T 0]
    exact zero_mem_skewHermitian
  rw [secondNumericalIndex, hs, Real.sInf_empty]

theorem secondNumericalIndex_punit_ne_one : secondNumericalIndex PUnit ≠ 1 := by
  rw [secondNumericalIndex_punit]
  exact zero_ne_one

/-! ### Remark 13 -/

/-- On `ℝ`, every operator of numerical radius zero vanishes at `1`. -/
theorem apply_one_eq_zero_of_mem_skewHermitian_real {S : ℝ →L[ℝ] ℝ}
    (hS : S ∈ skewHermitian ℝ) : S 1 = 0 := by
  have e := le_numericalRadius S isState_real_one
  rw [show numericalRadius S = 0 from hS] at e
  exact abs_nonpos_iff.mp e

/-- `ℝ` with `x = 1`, `f = id` and `g = id` meets every hypothesis of Remark 13,
`apply_eq_one_or_of_forall_skewHermitian`, `n'(ℝ) = 1` included. -/
theorem apply_eq_one_or_of_forall_skewHermitian_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X)
      (_ : secondNumericalIndex X = 1) (x : X)
      (_ : x ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) (f : StrongDual ℝ X)
      (_ : f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) (g : X →L[ℝ] X)
      (_ : ∀ y, ‖g y‖ = ‖y‖) (_ : ∀ S ∈ skewHermitian X, f (S (g x)) = 0), True :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, secondNumericalIndex_of_inner, 1,
    one_mem_extremePoints_closedBall, ContinuousLinearMap.id ℝ ℝ,
    id_mem_extremePoints_closedBall, ContinuousLinearMap.id ℝ ℝ, fun _ => rfl,
    fun _ hS => apply_one_eq_zero_of_mem_skewHermitian_real hS, trivial⟩

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
