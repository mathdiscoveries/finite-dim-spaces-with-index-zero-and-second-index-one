/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! The two equivalences of the source document's Definitions section for a nonzero real normed
space `X`: in finite dimension, `n(X) = 0` iff `Z(X) ≠ {0}`, by compactness of the unit sphere of
`L(X)`; and in any nonzero real normed space, `n'(X) = 1` iff `v(T) = dist(T, Z(X))` for every
`T`, since always `v(T) ≤ dist(T, Z(X))`. -/

public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem numericalIndex_bddBelow :
    BddBelow {r : ℝ | ∃ T : X →L[ℝ] X, ‖T‖ = 1 ∧ r = numericalRadius T} :=
  ⟨0, by rintro r ⟨T, -, rfl⟩; exact numericalRadius_nonneg T⟩

/-- A unit operator of numerical radius zero forces `n(X) = 0`. -/
theorem numericalIndex_eq_zero_of {S : X →L[ℝ] X} (hS : ‖S‖ = 1)
    (hv : numericalRadius S = 0) : numericalIndex X = 0 := by
  unfold numericalIndex
  refine le_antisymm ((csInf_le numericalIndex_bddBelow ⟨S, hS, rfl⟩).trans_eq hv) ?_
  refine le_csInf ⟨_, S, hS, rfl⟩ ?_
  rintro r ⟨T, -, rfl⟩
  exact numericalRadius_nonneg T

theorem exists_ne_zero_mem_skewHermitian (hZ : skewHermitian X ≠ {0}) :
    ∃ S ∈ skewHermitian X, S ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  exact hZ (Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_skewHermitian, hcon⟩)

variable [FiniteDimensional ℝ X] [Nontrivial X]

/-- On a nonzero finite-dimensional real normed space, `n(X) = 0` exactly when `Z(X) ≠ {0}`. -/
theorem numericalIndex_eq_zero_iff :
    numericalIndex X = 0 ↔ skewHermitian X ≠ {0} := by
  constructor
  · intro h0 hZ
    have hK : IsCompact (Metric.sphere (0 : X →L[ℝ] X) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : X →L[ℝ] X) 1).Nonempty :=
      ⟨ContinuousLinearMap.id ℝ X, by
        rw [mem_sphere_zero_iff_norm, ContinuousLinearMap.norm_id]⟩
    obtain ⟨T0, hT0, hmin⟩ := hK.exists_isMinOn hne continuous_numericalRadius.continuousOn
    have hT0' : ‖T0‖ = 1 := mem_sphere_zero_iff_norm.mp hT0
    have hle : numericalRadius T0 ≤ numericalIndex X := by
      unfold numericalIndex
      refine le_csInf ⟨_, T0, hT0', rfl⟩ ?_
      rintro r ⟨T, hT, rfl⟩
      exact hmin (mem_sphere_zero_iff_norm.mpr hT)
    have hv : numericalRadius T0 = 0 :=
      le_antisymm (hle.trans_eq h0) (numericalRadius_nonneg T0)
    have hmem : T0 ∈ skewHermitian X := hv
    rw [hZ, Set.mem_singleton_iff] at hmem
    rw [hmem, norm_zero] at hT0'
    exact zero_ne_one hT0'
  · intro hZ
    obtain ⟨S, hS, hS0⟩ := exists_ne_zero_mem_skewHermitian hZ
    have hS' : numericalRadius S = 0 := hS
    have hn : ‖‖S‖⁻¹ • S‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hS0)]
    refine numericalIndex_eq_zero_of hn ?_
    rw [numericalRadius_smul, hS', mul_zero]

omit [FiniteDimensional ℝ X] [Nontrivial X] in
theorem infDist_pos_of_notMem {T : X →L[ℝ] X} (hT : T ∉ skewHermitian X) :
    0 < Metric.infDist T (skewHermitian X) :=
  (isClosed_skewHermitian.notMem_iff_infDist_pos ⟨0, zero_mem_skewHermitian⟩).mp hT

omit [FiniteDimensional ℝ X] [Nontrivial X] in
theorem secondNumericalIndex_bddBelow :
    BddBelow {r : ℝ | ∃ T : X →L[ℝ] X, T ∉ skewHermitian X ∧
      r = numericalRadius T / Metric.infDist T (skewHermitian X)} :=
  ⟨0, by
    rintro r ⟨T, -, rfl⟩
    exact div_nonneg (numericalRadius_nonneg T) Metric.infDist_nonneg⟩

omit [FiniteDimensional ℝ X] in
/-- On a nonzero real normed space, `n'(X) = 1` exactly when `v(T) = dist(T, Z(X))` for every
operator `T`. -/
theorem secondNumericalIndex_eq_one_iff :
    secondNumericalIndex X = 1 ↔
      ∀ T : X →L[ℝ] X, numericalRadius T = Metric.infDist T (skewHermitian X) := by
  constructor
  · intro h1 T
    by_cases hT : T ∈ skewHermitian X
    · have hT' : numericalRadius T = 0 := hT
      rw [hT', Metric.infDist_zero_of_mem hT]
    · have hd := infDist_pos_of_notMem hT
      have hle : (1 : ℝ) ≤ numericalRadius T / Metric.infDist T (skewHermitian X) := by
        rw [← h1]
        unfold secondNumericalIndex
        exact csInf_le secondNumericalIndex_bddBelow ⟨T, hT, rfl⟩
      rw [le_div_iff₀ hd, one_mul] at hle
      exact le_antisymm (numericalRadius_le_infDist T) hle
  · intro h
    have hne : ContinuousLinearMap.id ℝ X ∉ skewHermitian X := id_notMem_skewHermitian
    have hall : ∀ T : X →L[ℝ] X, T ∉ skewHermitian X →
        numericalRadius T / Metric.infDist T (skewHermitian X) = 1 := fun T hT => by
      rw [h T]
      exact div_self (infDist_pos_of_notMem hT).ne'
    unfold secondNumericalIndex
    refine le_antisymm ?_ ?_
    · exact (csInf_le secondNumericalIndex_bddBelow ⟨_, hne, rfl⟩).trans_eq (hall _ hne)
    · refine le_csInf ⟨_, _, hne, rfl⟩ ?_
      rintro r ⟨T, hT, rfl⟩
      exact (hall T hT).ge

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
