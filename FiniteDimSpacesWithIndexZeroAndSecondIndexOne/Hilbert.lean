/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Reformulations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! States of a real Hilbert space: the functional of a state `(x, f)` is `⟪x, ·⟫`. Hence an
operator `S` with `⟪x, S x⟫ = 0` for all `x` has numerical radius zero; multiplication by `i` on
`ℂ`, as a real Hilbert space, is one, so `n(ℂ) = 0`. Conversely (KLMM Theorem 3.3, cited in
the source document; here in finite dimension), `v(T) = dist(T, Z(H))` for every `T`: the skew
part `(T - T†) / 2` lies in `Z(H)` and the norm of the symmetric part is its numerical radius.
So `n'(H) = 1`, and `ℂ` satisfies both hypotheses of the headline. -/

public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The functional of a state of a real Hilbert space is the inner product with its vector. -/
theorem state_apply_eq_inner {x : H} {f : StrongDual ℝ H} (h : IsState x f) (z : H) :
    f z = ⟪x, z⟫_ℝ := by
  have hu : ‖(InnerProductSpace.toDual ℝ H).symm f‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact h.2.1
  have hux : ⟪(InnerProductSpace.toDual ℝ H).symm f, x⟫_ℝ = 1 := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact h.2.2
  have e : (InnerProductSpace.toDual ℝ H).symm f = x :=
    (inner_eq_one_iff_of_norm_eq_one hu h.1).mp hux
  calc f z = ⟪(InnerProductSpace.toDual ℝ H).symm f, z⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply).symm
    _ = ⟪x, z⟫_ℝ := by rw [e]

/-- An operator with `⟪x, S x⟫ = 0` for every `x` lies in `Z(H)`. -/
theorem mem_skewHermitian_of_inner (S : H →L[ℝ] H) (hS : ∀ x : H, ⟪x, S x⟫_ℝ = 0) :
    S ∈ skewHermitian H := by
  show numericalRadius S = 0
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f h => ?_) (numericalRadius_nonneg _)
  rw [state_apply_eq_inner h, hS, abs_zero]

/-- Multiplication by `i` on `ℂ`, viewed as a real Hilbert space. -/
noncomputable def mulI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I

theorem mulI_mem_skewHermitian : mulI ∈ skewHermitian ℂ := by
  refine mem_skewHermitian_of_inner _ fun z => ?_
  rw [Complex.inner, mulI, ContinuousLinearMap.mul_apply']
  simp
  ring

theorem norm_mulI : ‖mulI‖ = 1 := by
  rw [mulI, ContinuousLinearMap.opNorm_mul_apply, Complex.norm_I]

theorem mulI_ne_zero : mulI ≠ 0 := by
  intro h
  have e := norm_mulI
  rw [h, norm_zero] at e
  exact zero_ne_one e

theorem skewHermitian_complex_ne : skewHermitian ℂ ≠ {0} := by
  intro h
  have hm := mulI_mem_skewHermitian
  rw [h, Set.mem_singleton_iff] at hm
  exact mulI_ne_zero hm

theorem numericalIndex_complex : numericalIndex ℂ = 0 :=
  numericalIndex_eq_zero_of norm_mulI mulI_mem_skewHermitian

/-- A unit vector with its inner-product functional is a state. -/
theorem isState_inner {x : H} (hx : ‖x‖ = 1) : IsState x (innerSL ℝ x) :=
  ⟨hx, by rw [innerSL_apply_norm]; exact hx, by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hx, one_pow]⟩

theorem abs_inner_le_numericalRadius (T : H →L[ℝ] H) (x : H) :
    |⟪T x, x⟫_ℝ| ≤ numericalRadius T * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hx' : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  have e := le_numericalRadius T (isState_inner hx')
  rw [innerSL_apply_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
    abs_mul, abs_mul, abs_inv, abs_norm, real_inner_comm] at e
  calc |⟪T x, x⟫_ℝ| = |⟪T x, x⟫_ℝ| * (‖x‖⁻¹ * ‖x‖) * (‖x‖⁻¹ * ‖x‖) := by
        rw [inv_mul_cancel₀ hn]
        ring
    _ = ‖x‖⁻¹ * (‖x‖⁻¹ * |⟪T x, x⟫_ℝ|) * ‖x‖ ^ 2 := by ring
    _ ≤ numericalRadius T * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right e (sq_nonneg _)

/-- On a real Hilbert space `v(T) = dist(T, Z(H))` for every operator `T`. -/
theorem numericalRadius_eq_infDist_of_inner (T : H →L[ℝ] H) :
    numericalRadius T = Metric.infDist T (skewHermitian H) := by
  refine le_antisymm (numericalRadius_le_infDist T) ?_
  let K : H →L[ℝ] H := (1 / 2 : ℝ) • (T - ContinuousLinearMap.adjoint T)
  have hKx : ∀ x, ⟪K x, x⟫_ℝ = 0 := fun x => by
    simp only [K, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      real_inner_smul_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm x (T x)]
    ring
  have hK : K ∈ skewHermitian H := mem_skewHermitian_of_inner K fun x => by
    rw [real_inner_comm]
    exact hKx x
  let A : H →L[ℝ] H := T - K
  have hAx : ∀ x, ⟪A x, x⟫_ℝ = ⟪T x, x⟫_ℝ := fun x => by
    simp only [A, ContinuousLinearMap.sub_apply, inner_sub_left, hKx, sub_zero]
  have hAsymm : (A : H →ₗ[ℝ] H).IsSymmetric := fun x y => by
    simp only [ContinuousLinearMap.coe_coe, A, K, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
    ring
  have hnorm : ‖A‖ ≤ numericalRadius T := by
    rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient A hAsymm]
    refine ciSup_le fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp [numericalRadius_nonneg]
    have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real]
    rw [hAx, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact abs_inner_le_numericalRadius T x
  calc Metric.infDist T (skewHermitian H) ≤ dist T K := Metric.infDist_le_dist_of_mem hK
    _ = ‖A‖ := dist_eq_norm T K
    _ ≤ numericalRadius T := hnorm

/-- A nonzero real Hilbert space has `n'(H) = 1`. -/
theorem secondNumericalIndex_of_inner [Nontrivial H] :
    secondNumericalIndex H = 1 :=
  secondNumericalIndex_eq_one_iff.mpr numericalRadius_eq_infDist_of_inner

theorem secondNumericalIndex_complex : secondNumericalIndex ℂ = 1 :=
  secondNumericalIndex_of_inner

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
