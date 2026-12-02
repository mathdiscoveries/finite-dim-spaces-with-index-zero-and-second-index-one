/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Defs
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! Basic facts about states and the numerical radius: it is a seminorm bounded by the operator
norm, it is `1`-Lipschitz, and `Z(X)` contains `0`. Nontrivial spaces have states. -/

public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem state_apply_le (T : X →L[ℝ] X) {x : X} {f : StrongDual ℝ X} (h : IsState x f) :
    |f (T x)| ≤ ‖T‖ := by
  have hf := f.le_opNorm (T x)
  have hx := T.le_opNorm x
  rw [Real.norm_eq_abs, h.2.1, one_mul] at hf
  rw [h.1, mul_one] at hx
  exact hf.trans hx

theorem numericalRadius_bddAbove (T : X →L[ℝ] X) :
    BddAbove {r : ℝ | ∃ (x : X) (f : StrongDual ℝ X), IsState x f ∧ r = |f (T x)|} :=
  ⟨‖T‖, fun _ ⟨_, _, hy, ha⟩ => ha ▸ state_apply_le T hy⟩

theorem le_numericalRadius (T : X →L[ℝ] X) {x : X} {f : StrongDual ℝ X} (h : IsState x f) :
    |f (T x)| ≤ numericalRadius T :=
  le_csSup (numericalRadius_bddAbove T) ⟨x, f, h, rfl⟩

theorem numericalRadius_nonneg (T : X →L[ℝ] X) : 0 ≤ numericalRadius T := by
  apply Real.sSup_nonneg
  rintro a ⟨x, f, _, rfl⟩
  exact abs_nonneg _

theorem numericalRadius_le_of {T : X →L[ℝ] X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (x : X) (f : StrongDual ℝ X), IsState x f → |f (T x)| ≤ M) :
    numericalRadius T ≤ M := by
  apply Real.sSup_le _ hM
  rintro a ⟨x, f, hxf, rfl⟩
  exact h x f hxf

theorem numericalRadius_zero : numericalRadius (0 : X →L[ℝ] X) = 0 :=
  le_antisymm (numericalRadius_le_of le_rfl fun x f _ => by simp) (numericalRadius_nonneg _)

theorem numericalRadius_le_norm (T : X →L[ℝ] X) : numericalRadius T ≤ ‖T‖ :=
  numericalRadius_le_of (norm_nonneg _) fun _ _ h => state_apply_le T h

theorem numericalRadius_add_le (S T : X →L[ℝ] X) :
    numericalRadius (S + T) ≤ numericalRadius S + numericalRadius T := by
  refine numericalRadius_le_of
    (add_nonneg (numericalRadius_nonneg S) (numericalRadius_nonneg T)) fun x f h => ?_
  rw [ContinuousLinearMap.add_apply, map_add]
  exact (abs_add_le _ _).trans (add_le_add (le_numericalRadius S h) (le_numericalRadius T h))

theorem numericalRadius_smul_le (c : ℝ) (T : X →L[ℝ] X) :
    numericalRadius (c • T) ≤ |c| * numericalRadius T := by
  refine numericalRadius_le_of
    (mul_nonneg (abs_nonneg c) (numericalRadius_nonneg T)) fun x f h => ?_
  rw [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_numericalRadius T h) (abs_nonneg c)

theorem numericalRadius_smul (c : ℝ) (T : X →L[ℝ] X) :
    numericalRadius (c • T) = |c| * numericalRadius T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [numericalRadius_zero]
  refine le_antisymm (numericalRadius_smul_le c T) ?_
  have e := numericalRadius_smul_le c⁻¹ (c • T)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at e
  have hpos : 0 < |c| := abs_pos.mpr hc
  calc |c| * numericalRadius T ≤ |c| * (|c|⁻¹ * numericalRadius (c • T)) :=
        mul_le_mul_of_nonneg_left e hpos.le
    _ = numericalRadius (c • T) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

theorem numericalRadius_neg (T : X →L[ℝ] X) : numericalRadius (-T) = numericalRadius T := by
  rw [← neg_one_smul ℝ T, numericalRadius_smul, abs_neg, abs_one, one_mul]

/-- `v(T) ≤ v(S) + ‖T - S‖`. -/
theorem numericalRadius_le_add_norm_sub (T S : X →L[ℝ] X) :
    numericalRadius T ≤ numericalRadius S + ‖T - S‖ := by
  have e := numericalRadius_add_le S (T - S)
  have hST : S + (T - S) = T := by abel
  rw [hST] at e
  linarith [numericalRadius_le_norm (T - S)]

theorem lipschitzWith_numericalRadius :
    LipschitzWith 1 (numericalRadius : (X →L[ℝ] X) → ℝ) :=
  LipschitzWith.of_le_add fun T S => by
    rw [dist_eq_norm]
    exact numericalRadius_le_add_norm_sub T S

theorem continuous_numericalRadius :
    Continuous (numericalRadius : (X →L[ℝ] X) → ℝ) :=
  lipschitzWith_numericalRadius.continuous

theorem zero_mem_skewHermitian : (0 : X →L[ℝ] X) ∈ skewHermitian X :=
  numericalRadius_zero

theorem add_mem_skewHermitian {S T : X →L[ℝ] X} (hS : S ∈ skewHermitian X)
    (hT : T ∈ skewHermitian X) : S + T ∈ skewHermitian X := by
  have hS' : numericalRadius S = 0 := hS
  have hT' : numericalRadius T = 0 := hT
  have e := numericalRadius_add_le S T
  rw [hS', hT', add_zero] at e
  exact le_antisymm e (numericalRadius_nonneg _)

theorem smul_mem_skewHermitian (c : ℝ) {S : X →L[ℝ] X} (hS : S ∈ skewHermitian X) :
    c • S ∈ skewHermitian X := by
  have hS' : numericalRadius S = 0 := hS
  show numericalRadius (c • S) = 0
  rw [numericalRadius_smul, hS', mul_zero]

theorem isClosed_skewHermitian : IsClosed (skewHermitian X) :=
  isClosed_eq continuous_numericalRadius continuous_const

/-- `v(T) ≤ dist(T, Z(X))`. -/
theorem numericalRadius_le_infDist (T : X →L[ℝ] X) :
    numericalRadius T ≤ Metric.infDist T (skewHermitian X) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨K, hK, hd⟩ :=
    (Metric.infDist_lt_iff ⟨0, zero_mem_skewHermitian⟩).mp hlt
  have hK' : numericalRadius K = 0 := hK
  have e := numericalRadius_le_add_norm_sub T K
  rw [hK', zero_add, ← dist_eq_norm] at e
  exact absurd hd (not_lt.mpr e)

/-- `exists_dual_vector''` over `ℝ`, with the cast `ℝ → ℝ` unfolded. -/
theorem exists_dual_le_one {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (x : V) :
    ∃ g : StrongDual ℝ V, ‖g‖ ≤ 1 ∧ g x = ‖x‖ := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ x
  exact ⟨g, hg, hgx.trans (by rfl)⟩

/-- `exists_dual_vector` over `ℝ`, with the cast `ℝ → ℝ` unfolded. -/
theorem exists_dual_eq_one {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (x : V)
    (hx : ‖x‖ ≠ 0) : ∃ g : StrongDual ℝ V, ‖g‖ = 1 ∧ g x = ‖x‖ := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector ℝ x hx
  exact ⟨g, hg, hgx.trans (by rfl)⟩

variable [Nontrivial X]

theorem exists_state : ∃ (x : X) (f : StrongDual ℝ X), IsState x f := by
  obtain ⟨x, hx⟩ := exists_norm_eq X (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨f, hf, hfx⟩ := exists_dual_eq_one x (by rw [hx]; exact one_ne_zero)
  exact ⟨x, f, hx, hf, hfx.trans hx⟩

theorem numericalRadius_id : numericalRadius (ContinuousLinearMap.id ℝ X) = 1 := by
  refine le_antisymm ((numericalRadius_le_norm _).trans_eq ContinuousLinearMap.norm_id) ?_
  obtain ⟨x, f, h⟩ := exists_state (X := X)
  have e := le_numericalRadius (ContinuousLinearMap.id ℝ X) h
  rwa [ContinuousLinearMap.id_apply, h.2.2, abs_one] at e

theorem id_notMem_skewHermitian : ContinuousLinearMap.id ℝ X ∉ skewHermitian X := by
  intro h
  have h' : numericalRadius (ContinuousLinearMap.id ℝ X) = 0 := h
  rw [numericalRadius_id] at h'
  exact one_ne_zero h'

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
