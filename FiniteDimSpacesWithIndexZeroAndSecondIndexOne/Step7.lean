/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Tools
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Scalar

/-! Dual face rigidity in a nonzero finite-dimensional real normed space with `n'(X) = 1`.
For a normal vector `y` of a frame and `h = Q y`, the face `F*_y = {f ∈ B* : f y = 1}` is `{h}`.

Dual face uniqueness with explicit constants. If `F*_y` had a
second point, two of its points `f⁺, f⁻` and a vector `w` would have `f^± w = ±1` and `|κ w| ≤ 1`
on `F*_y`. The key lemma makes `u = (y_{c,σ} ⊗ f⁺ + y_{c,-σ} ⊗ f⁻)/2` vanish on `Z(X)`, so
`n'(X) = 1` gives `v(T_a) ≥ √(1 + a²)` for `T_a z = h(z) y + a h'(z) w`. Starting from a state
attaining `v(T_a)`, we adjust signs to get a pair in the two balls that contradicts consequence
(S) of Step 4 for one small fixed `a`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem abs_le_of_sq_le {x b : ℝ} (h : x ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : |x| ≤ b := by
  have := Real.abs_le_sqrt h
  rwa [Real.sqrt_sq hb] at this

theorem abs_le_one_of_sq_le {x : ℝ} (h : x ^ 2 ≤ 1) : |x| ≤ 1 :=
  abs_le_of_sq_le (by rw [one_pow]; exact h) zero_le_one

/-- **G4.** A state annihilates `Z(X)`. -/
theorem apply_eq_zero_of_isState {x : X} {f : StrongDual ℝ X} (h : IsState x f)
    {T : X →L[ℝ] X} (hT : T ∈ skewHermitian X) : f (T x) = 0 := by
  have e := le_numericalRadius T h
  have hT' : numericalRadius T = 0 := hT
  rw [hT'] at e
  exact abs_nonpos_iff.mp e

/-- A small positive `η` for Step 7. -/
theorem exists_small (c0 K : ℝ) (hc0 : 0 < c0) (hK : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η * (c0 * K + 9 / 8 + 1 + K) ≤ c0 / 8 := by
  have hD : 0 < c0 * K + 9 / 8 + 1 + K := by positivity
  refine ⟨min (1 / 2) (c0 / (8 * (c0 * K + 9 / 8 + 1 + K))), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  have h := min_le_right (1 / 2 : ℝ) (c0 / (8 * (c0 * K + 9 / 8 + 1 + K)))
  have := mul_le_mul_of_nonneg_right h hD.le
  have e : c0 / (8 * (c0 * K + 9 / 8 + 1 + K)) * (c0 * K + 9 / 8 + 1 + K) = c0 / 8 := by
    field_simp
  linarith

/-- The final arithmetic of Step 7. -/
theorem step7_arith {a η M ε ω Qz ky ψ θ kr kJr : ℝ} (ha : 0 < a) (hη : 0 < η)
    (ha1 : a ≤ η / 2) (hη2 : η ≤ 1 / 2) (hε : 0 < ε) (hω : 0 < ω)
    (hηb : η * (ε * ω * (2 + M) + 9 / 8 + 1 + (2 + M)) ≤ ε * ω / 8)
    (hζ : 1 - Qz ≤ 9 / 8 * a ^ 2) (hA : 1 - ky ≤ a ^ 2 * η ^ 2) (hψa : a / 2 ≤ |ψ|)
    (hky : 1 / 2 ≤ ky) (hky1 : ky ≤ 1) (hQz0 : 0 < Qz) (hQz1 : Qz ≤ 1)
    (hθ : |θ| ≤ 2 * (a * η)) (hψ1 : |ψ| ≤ 1) (hkr : |kr| ≤ M * (a * η))
    (hkJr : |kJr| ≤ M * (a * η))
    (hC3 : ε * (ω * |kJr + Qz * θ - ψ * ky|) ≤ 1 - (kr + Qz * ky + ψ * θ)) : False := by
  have hQk : Qz + ky - 1 ≤ Qz * ky := by
    have := mul_nonneg (sub_nonneg.mpr hQz1) (sub_nonneg.mpr hky1)
    linarith
  have hψθ : |ψ * θ| ≤ 2 * (a * η) := by
    rw [abs_mul]
    have := mul_le_mul hψ1 hθ (abs_nonneg _) zero_le_one
    linarith
  have hQθ : |Qz * θ| ≤ 2 * (a * η) := by
    rw [abs_mul, abs_of_pos hQz0]
    have := mul_le_mul hQz1 hθ (abs_nonneg _) zero_le_one
    linarith
  have hψk : a / 4 ≤ |ψ * ky| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < ky)]
    have := mul_le_mul hψa hky (by norm_num) (abs_nonneg _)
    linarith
  have hup : 1 - (kr + Qz * ky + ψ * θ) ≤ 9 / 8 * a ^ 2 + a ^ 2 * η ^ 2 + (2 + M) * (a * η) := by
    have := abs_le.mp hψθ
    have := abs_le.mp hkr
    linarith
  have hlow : a / 4 - (2 + M) * (a * η) ≤ |kJr + Qz * θ - ψ * ky| := by
    have h1 := abs_sub_abs_le_abs_sub (ψ * ky) (kJr + Qz * θ)
    have h2 := abs_add_le kJr (Qz * θ)
    have h3 : |ψ * ky - (kJr + Qz * θ)| = |kJr + Qz * θ - ψ * ky| := abs_sub_comm _ _
    linarith
  have hc : 0 < ε * ω := mul_pos hε hω
  have hfin := mul_le_mul_of_nonneg_left hlow hc.le
  have e : ε * (ω * |kJr + Qz * θ - ψ * ky|) = ε * ω * |kJr + Qz * θ - ψ * ky| := by ring
  have haη : a ≤ η := by linarith
  have h1 : a * a ≤ a * η := mul_le_mul_of_nonneg_left haη ha.le
  have haη1 : a * η ≤ 1 / 2 * (1 / 2) :=
    mul_le_mul (by linarith : a ≤ 1 / 2) hη2 hη.le (by norm_num)
  have h2 : a * η * (a * η) ≤ a * η * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_pos ha hη).le
  have h3 := mul_le_mul_of_nonneg_left hηb ha.le
  have h4 : 0 < a * (ε * ω) := mul_pos ha hc
  linarith

namespace Frame

variable {F : Frame X} {y : X}

theorem isState_of_apply_eq_one (hy : F.IsNormal y) {f : StrongDual ℝ X} (hf : ‖f‖ ≤ 1)
    (hf1 : f y = 1) : IsState y f := by
  refine ⟨hy.norm, le_antisymm hf ?_, hf1⟩
  have := f.le_opNorm y
  rwa [hf1, hy.norm, mul_one, norm_one] at this

/-- The key lemma read at `y`: `f (T (J y))` is the same for every state `(y, f)`. -/
theorem exists_apply_J_eq (hy : F.IsNormal y) {T : X →L[ℝ] X} (hT : T ∈ skewHermitian X) :
    ∃ d : ℝ, ∀ f : StrongDual ℝ X, IsState y f → f (T (F.J y)) = d := by
  obtain ⟨T', hT', c, e⟩ := F.key y hy.top T hT
  refine ⟨F.ω⁻¹ * c, fun f hf => ?_⟩
  have h0 := apply_eq_zero_of_isState hf hT'
  rw [Frame.J, map_smul, map_smul, e, map_add, map_smul, h0, hf.2.2, smul_eq_mul, smul_eq_mul,
    zero_add, mul_one]

theorem isTop_sub (hy : F.IsNormal y) (z : X) (c d : ℝ) :
    F.IsTop (F.Pr z - c • y - d • F.J y) := by
  have h1 := F.isTop_pr z
  have h2 := hy.top
  have h3 := isTop_J hy
  unfold IsTop at *
  simp only [map_sub, map_smul, h1, h2, h3]
  module

theorem Q_J_J_of_isTop {r : X} (hr : F.IsTop r) : F.Q (F.J r) (F.J r) = F.Q r r := by
  rw [Frame.J, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    F.Q_S_S hr]
  have := F.hω.ne'
  field_simp

theorem S_J (hy : F.IsNormal y) : F.S (F.J y) = -F.ω • y := by
  rw [Frame.J, map_smul, hy.top, smul_smul]
  have := F.hω.ne'
  congr 1
  field_simp

theorem S_y (hy : F.IsNormal y) : F.S y = F.ω • F.J y := by
  rw [Frame.J, smul_smul, mul_inv_cancel₀ F.hω.ne', one_smul]

/-- In finite dimension, if `y` is normal and `F*_y` contains a point other than `h = Q y`,
two points of the face take values `1` and `-1` on some `w` with `|κ w| ≤ 1` throughout the face. -/
theorem exists_dualFace_sep [FiniteDimensional ℝ X] (hy : F.IsNormal y) {f : StrongDual ℝ X}
    (hf : ‖f‖ ≤ 1) (hf1 : f y = 1) (hne : f ≠ F.Q y) :
    ∃ (fp fm : StrongDual ℝ X) (w : X), ‖fp‖ ≤ 1 ∧ fp y = 1 ∧ ‖fm‖ ≤ 1 ∧ fm y = 1 ∧
      fp w = 1 ∧ fm w = -1 ∧ ∀ κ : StrongDual ℝ X, ‖κ‖ ≤ 1 → κ y = 1 → |κ w| ≤ 1 := by
  set K := Metric.closedBall (0 : StrongDual ℝ X) 1 ∩ {κ | κ y = 1} with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ y).continuous continuous_const)
  obtain ⟨w0, hw0⟩ : ∃ w0, f w0 ≠ F.Q y w0 := by
    by_contra hc
    push_neg at hc
    exact hne (ContinuousLinearMap.ext hc)
  have hfK : f ∈ K := ⟨mem_closedBall_zero_iff.mpr hf, hf1⟩
  have hhK : F.Q y ∈ K := ⟨mem_closedBall_zero_iff.mpr (norm_Q_le hy hy.one hy.top), hy.one⟩
  have hg : Continuous fun κ : StrongDual ℝ X => κ w0 :=
    (ContinuousLinearMap.apply ℝ ℝ w0).continuous
  have hKne : K.Nonempty := ⟨f, hfK⟩
  obtain ⟨fm, hfmK, hmin⟩ := hK.exists_isMinOn hKne hg.continuousOn
  obtain ⟨fp, hfpK, hmax⟩ := hK.exists_isMaxOn hKne hg.continuousOn
  have hm1f : fm w0 ≤ f w0 := hmin hfK
  have hm1h : fm w0 ≤ F.Q y w0 := hmin hhK
  have hm2f : f w0 ≤ fp w0 := hmax hfK
  have hm2h : F.Q y w0 ≤ fp w0 := hmax hhK
  have hlt : fm w0 < fp w0 := by
    rcases lt_or_gt_of_ne hw0 with h | h <;> linarith
  have hd : 0 < fp w0 - fm w0 := by linarith
  set w := (2 / (fp w0 - fm w0)) • w0 - ((fm w0 + fp w0) / (fp w0 - fm w0)) • y with hw
  have hval : ∀ κ : StrongDual ℝ X, κ y = 1 →
      κ w = (2 * κ w0 - (fm w0 + fp w0)) / (fp w0 - fm w0) := by
    intro κ hκ
    rw [hw, map_sub, map_smul, map_smul, hκ, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨fp, fm, w, mem_closedBall_zero_iff.mp hfpK.1, hfpK.2, mem_closedBall_zero_iff.mp hfmK.1,
    hfmK.2, ?_, ?_, fun κ hκ hκ1 => ?_⟩
  · rw [hval fp hfpK.2, div_eq_one_iff_eq hd.ne']
    ring
  · rw [hval fm hfmK.2, div_eq_iff hd.ne']
    ring
  · have hκK : κ ∈ K := ⟨mem_closedBall_zero_iff.mpr hκ, hκ1⟩
    have h1 : fm w0 ≤ κ w0 := hmin hκK
    have h2 : κ w0 ≤ fp w0 := hmax hκK
    rw [hval κ hκ1, abs_div, abs_of_pos hd, div_le_one hd, abs_le]
    constructor <;> linarith

/-- The operator `T_a z = h(z) y + a h'(z) w`. -/
noncomputable def opT (F : Frame X) (y w : X) (a : ℝ) : X →L[ℝ] X :=
  (F.Q y).smulRight y + a • (F.Q (F.J y)).smulRight w

theorem opT_apply (w : X) (a : ℝ) (z : X) :
    F.opT y w a z = F.Q y z • y + a • (F.Q (F.J y) z • w) := by
  simp only [opT, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]

/-- **The lower bound of Step 7.** -/
theorem add_mul_le_numericalRadius_opT [Nontrivial X] [FiniteDimensional ℝ X]
    (hv : secondNumericalIndex X = 1) (hy : F.IsNormal y) {fp fm : StrongDual ℝ X} {w : X}
    (hfp : ‖fp‖ ≤ 1) (hfp1 : fp y = 1) (hfm : ‖fm‖ ≤ 1) (hfm1 : fm y = 1) (hfpw : fp w = 1)
    (hfmw : fm w = -1) {c σ : ℝ} (hcs : c ^ 2 + σ ^ 2 = 1) (a : ℝ) :
    c + a * σ ≤ numericalRadius (F.opT y w a) := by
  have hstp := isState_of_apply_eq_one hy hfp hfp1
  have hstm := isState_of_apply_eq_one hy hfm hfm1
  have hcs' : c ^ 2 + (-σ) ^ 2 = 1 := by rw [neg_sq]; exact hcs
  have hZ : ∀ S ∈ skewHermitian X,
      fp (S (c • y + σ • F.J y)) + fm (S (c • y + (-σ) • F.J y)) = 0 := by
    intro S hS
    obtain ⟨d, hd⟩ := exists_apply_J_eq hy hS
    have e1 := apply_eq_zero_of_isState hstp hS
    have e2 := apply_eq_zero_of_isState hstm hS
    have e3 := hd fp hstp
    have e4 := hd fm hstm
    simp only [map_add, map_smul, smul_eq_mul, e1, e2, e3, e4]
    ring
  have h := half_add_le_numericalRadius hv (norm_rot hy hcs).le (norm_rot hy hcs').le hfp hfm hZ
    (F.opT y w a)
  have h1 := Q_y_J hy
  have h2 := Q_J_y hy
  have h3 := Q_J_J hy
  have e : (fp (F.opT y w a (c • y + σ • F.J y)) + fm (F.opT y w a (c • y + (-σ) • F.J y))) / 2 =
      c + a * σ := by
    simp only [opT_apply, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, h1, h2, h3, hy.one, hfp1, hfm1, hfpw, hfmw]
    ring
  rw [e] at h
  exact h

/-- From an attaining state obtain `z ∈ B` and `κ ∈ B*` with `κ (S z) = 0`, `κ (T_a z) ≥ s`,
`h(z) > 0` and `κ(y) > 0`. -/
theorem exists_good_state [FiniteDimensional ℝ X] [Nontrivial X] (hy : F.IsNormal y) {w : X}
    {a s : ℝ}
    (hexp : ∀ (z : X) (κ : StrongDual ℝ X),
      κ (F.opT y w a z) = F.Q y z * κ y + a * (F.Q (F.J y) z * κ w))
    (hsmall : ∀ (z : X) (κ : StrongDual ℝ X), ‖z‖ ≤ 1 → ‖κ‖ ≤ 1 →
      |a * (F.Q (F.J y) z * κ w)| ≤ a * ‖w‖)
    (hlow : s ≤ numericalRadius (F.opT y w a)) (hsw : a * ‖w‖ < s) :
    ∃ (z : X) (κ : StrongDual ℝ X), ‖z‖ ≤ 1 ∧ ‖κ‖ ≤ 1 ∧ κ (F.S z) = 0 ∧
      s ≤ κ (F.opT y w a z) ∧ 0 < F.Q y z ∧ 0 < κ y := by
  obtain ⟨z0, κ0, hst, hvT⟩ := exists_state_eq_numericalRadius (F.opT y w a)
  have hκS0 : κ0 (F.S z0) = 0 := apply_eq_zero_of_isState hst F.hS
  have hκ0 : ‖κ0‖ ≤ 1 := hst.2.1.le
  obtain ⟨z1, hz1, hS1, hT1⟩ : ∃ z1 : X, ‖z1‖ ≤ 1 ∧ κ0 (F.S z1) = 0 ∧
      s ≤ κ0 (F.opT y w a z1) := by
    rcases le_or_gt 0 (κ0 (F.opT y w a z0)) with h | h
    · exact ⟨z0, hst.1.le, hκS0, by rw [abs_of_nonneg h] at hvT; linarith⟩
    · refine ⟨-z0, by rw [norm_neg]; exact hst.1.le, by rw [map_neg, map_neg, hκS0, neg_zero], ?_⟩
      rw [abs_of_neg h] at hvT
      rw [map_neg, map_neg]
      linarith
  have hp : 0 < F.Q y z1 * κ0 y := by
    have := hexp z1 κ0
    have := abs_le.mp (hsmall z1 κ0 hz1 hκ0)
    linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨z1, κ0, hz1, hκ0, hS1, hT1, h1, h2⟩
  · refine ⟨-z1, -κ0, by rw [norm_neg]; exact hz1, by rw [norm_neg]; exact hκ0, ?_, ?_, ?_, ?_⟩
    · rw [map_neg, map_neg, ContinuousLinearMap.neg_apply, hS1, neg_zero, neg_zero]
    · rw [map_neg, map_neg, ContinuousLinearMap.neg_apply, neg_neg]; exact hT1
    · rw [map_neg]; linarith
    · rw [ContinuousLinearMap.neg_apply]; linarith

set_option maxHeartbeats 400000 in
/-- **Step 7.** In a nonzero finite-dimensional real normed space with `n'(X) = 1`, if `y` is
normal for a frame and `h = Q y`, then `F*_y = {h}`. -/
theorem eq_of_apply_eq_one [FiniteDimensional ℝ X] [Nontrivial X]
    (hv : secondNumericalIndex X = 1) (hy : F.IsNormal y) {f : StrongDual ℝ X}
    (hf : ‖f‖ ≤ 1) (hf1 : f y = 1) : f = F.Q y := by
  by_contra hne
  obtain ⟨fp, fm, w, hfp, hfp1, hfm, hfm1, hfpw, hfmw, hwK⟩ := exists_dualFace_sep hy hf hf1 hne
  obtain ⟨M, hM, hMb⟩ := exists_norm_le_sqrt_Q F.posForm
  have hMb' : ∀ x, ‖x‖ ≤ M * Real.sqrt (F.Q x x) := hMb
  have hc0 : 0 < F.ε * F.ω := mul_pos F.hε F.hω
  obtain ⟨η, hη, hη2, hηb⟩ := exists_small (F.ε * F.ω) (2 + M) hc0 (by linarith)
  have hδ : 0 < η ^ 2 / 16 := by positivity
  -- A5 on `B*` with `φ κ = κ y` and `k κ = κ w`
  obtain ⟨A0, hA0, hA0b⟩ := exists_nhds_face (K := Metric.closedBall (0 : StrongDual ℝ X) 1)
    (isCompact_closedBall _ _) (φ := fun κ => κ y) (k := fun κ => κ w)
    (ContinuousLinearMap.apply ℝ ℝ y).continuous (ContinuousLinearMap.apply ℝ ℝ w).continuous
    (fun κ hκ => apply_le_one (mem_closedBall_zero_iff.mp hκ) hy.norm.le)
    (fun κ hκ h1 => hwK κ (mem_closedBall_zero_iff.mp hκ) h1) hδ
  -- the one value of `a`
  have hw1 : 0 < ‖w‖ + 1 := by positivity
  set a := min (η / 2) (min (1 / (2 * (‖w‖ + 1))) (A0 / (‖w‖ + 1))) with ha_def
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha1 : a ≤ η / 2 := min_le_left _ _
  have haw : a * ‖w‖ ≤ 1 / 2 := by
    have h := (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' ha_def.symm
    have := mul_le_mul_of_nonneg_right h hw1.le
    have e : 1 / (2 * (‖w‖ + 1)) * (‖w‖ + 1) = 1 / 2 := by field_simp
    linarith
  have haA : a * ‖w‖ ≤ A0 := by
    have h := (min_le_right _ _).trans (min_le_right _ _) |>.trans_eq' ha_def.symm
    have := mul_le_mul_of_nonneg_right h hw1.le
    have e : A0 / (‖w‖ + 1) * (‖w‖ + 1) = A0 := by field_simp
    linarith
  -- the lower bound `√(1 + a²) ≤ v(T_a)`
  set s := Real.sqrt (1 + a ^ 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg a])
  have hlow : s ≤ numericalRadius (F.opT y w a) := by
    have hcs : (1 / s) ^ 2 + (a / s) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, one_pow, ← hs2, div_self (by positivity)]
    have h := add_mul_le_numericalRadius_opT hv hy hfp hfp1 hfm hfm1 hfpw hfmw hcs a
    have e : 1 / s + a * (a / s) = s := by
      field_simp
      linarith
    rwa [e] at h
  -- a pair in the two balls with κ (S z) = 0, κ (T_a z) ≥ s, h(z) > 0 and κ(y) > 0
  have hexp : ∀ (z : X) (κ : StrongDual ℝ X),
      κ (F.opT y w a z) = F.Q y z * κ y + a * (F.Q (F.J y) z * κ w) := by
    intro z κ
    rw [opT_apply, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hsmall : ∀ (z : X) (κ : StrongDual ℝ X), ‖z‖ ≤ 1 → ‖κ‖ ≤ 1 →
      |a * (F.Q (F.J y) z * κ w)| ≤ a * ‖w‖ := by
    intro z κ hz hκ
    have hq := sq_add_sq_le_one hy hz
    have h1 : |F.Q (F.J y) z| ≤ 1 :=
      abs_le_one_of_sq_le (by linarith [sq_nonneg (F.Q y z)])
    have h2 : |κ w| ≤ ‖w‖ := abs_apply_le hκ w
    rw [abs_mul, abs_mul, abs_of_pos ha]
    have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  obtain ⟨z, κ, hz, hκ, hκS, hTz, hhz, hκy⟩ :=
    exists_good_state hy hexp hsmall hlow (by linarith)
  -- the numbers of the scalar lemma
  have hQz := sq_add_sq_le_one hy hz
  have hQz1 : F.Q y z ≤ 1 :=
    le_of_abs_le (abs_le_one_of_sq_le (by linarith [sq_nonneg (F.Q (F.J y) z)]))
  have hκy1 : κ y ≤ 1 := apply_le_one hκ hy.norm.le
  have hdual := dual_sq_add_sq_le_one hy hκ
  have hTz' := hexp z κ
  have hsm := abs_le.mp (hsmall z κ hz hκ)
  have hprod1 : F.Q y z * κ y ≤ F.Q y z := mul_le_of_le_one_right hhz.le hκy1
  have hprod2 : F.Q y z * κ y ≤ κ y := mul_le_of_le_one_left hκy.le hQz1
  have hζ : 1 - F.Q y z ≤ a * ‖w‖ := by linarith
  have hA : 1 - κ y ≤ a * ‖w‖ := by linarith
  have hτ : |κ w| ≤ 1 + η ^ 2 / 16 := hA0b κ (mem_closedBall_zero_iff.mpr hκ) (by linarith)
  have hψ2 : F.Q (F.J y) z ^ 2 ≤ 2 * (1 - F.Q y z) := by
    linarith [sq_nonneg (F.Q y z - 1)]
  have hmain : s ≤ (1 - (1 - F.Q y z)) * (1 - (1 - κ y)) + a * κ w * F.Q (F.J y) z := by
    have e : (1 - (1 - F.Q y z)) * (1 - (1 - κ y)) + a * κ w * F.Q (F.J y) z =
        F.Q y z * κ y + a * (F.Q (F.J y) z * κ w) := by ring
    rw [e]
    linarith
  have hη4 : a ≤ 1 / 2 := by linarith
  have hδ16 : η ^ 2 / 16 ≤ 1 / 16 := by
    have := mul_le_mul hη2 hη2 hη.le (by norm_num)
    linarith
  obtain ⟨hζ9, hAq, hψa, h2ζ⟩ := scalar_bound ha hη4 hδ.le hδ16 (by linarith) (by linarith)
    (by linarith) (by linarith) hτ hψ2 hmain
  -- `ρ² ≤ η²`
  have hρ : a ^ 2 * (a ^ 2 / 2 + 8 * (η ^ 2 / 16)) ≤ a ^ 2 * η ^ 2 := by
    have h1 : a * a ≤ η / 2 * (η / 2) := mul_le_mul ha1 ha1 ha.le (by linarith)
    have := mul_le_mul_of_nonneg_left (by linarith : a ^ 2 / 2 + 8 * (η ^ 2 / 16) ≤ η ^ 2)
      (sq_nonneg a)
    linarith
  -- the remainder `r` of `P z` in the top space
  set ψ := F.Q (F.J y) z with hψ_def
  set r := F.Pr z - F.Q y z • y - ψ • F.J y with hr_def
  have hrT : F.IsTop r := isTop_sub hy z _ _
  have hbes := bessel hy z
  have hPz : F.Q (F.Pr z) (F.Pr z) ≤ 1 := hy.max _ (F.isTop_pr z) ((F.pr_norm z).trans hz)
  have hrr : F.Q r r ≤ (a * η) ^ 2 := by
    linarith [sq_nonneg (1 - F.Q y z)]
  have hsr : Real.sqrt (F.Q r r) ≤ a * η := by
    have := Real.sqrt_le_sqrt hrr
    rwa [Real.sqrt_sq (by positivity)] at this
  have hnr : ‖r‖ ≤ M * (a * η) :=
    (hMb' r).trans (mul_le_mul_of_nonneg_left hsr hM.le)
  have hnJr : ‖F.J r‖ ≤ M * (a * η) := by
    have := hMb' (F.J r)
    rw [Q_J_J_of_isTop hrT] at this
    exact this.trans (mul_le_mul_of_nonneg_left hsr hM.le)
  have hθ : |κ (F.J y)| ≤ 2 * (a * η) := by
    refine abs_le_of_sq_le ?_ (by positivity)
    linarith [sq_nonneg (1 - κ y)]
  have hψ1 : |ψ| ≤ 1 := abs_le_one_of_sq_le (by linarith [sq_nonneg (F.Q y z)])
  -- `κ (P z)` and `κ (S (P z))`
  have hdecomp : F.Pr z = r + F.Q y z • y + ψ • F.J y := by rw [hr_def]; abel
  have hκPz : κ (F.Pr z) = κ r + F.Q y z * κ y + ψ * κ (F.J y) := by
    rw [hdecomp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hSr : F.S r = F.ω • F.J r := by
    rw [Frame.J, smul_smul, mul_inv_cancel₀ F.hω.ne', one_smul]
  have hSPz : κ (F.S (F.Pr z)) =
      F.ω * (κ (F.J r) + F.Q y z * κ (F.J y) - ψ * κ y) := by
    rw [hdecomp]
    simp only [map_add, map_smul, S_y hy, S_J hy, hSr, map_neg, smul_eq_mul, neg_smul]
    ring
  have hC3 := F.eps_abs_le hz hκ hκS
  rw [hSPz, abs_mul, abs_of_pos F.hω, hκPz] at hC3
  exact step7_arith ha hη ha1 hη2 F.hε F.hω hηb (by linarith) (by linarith) hψa (by linarith)
    hκy1 hhz hQz1 hθ hψ1 ((abs_apply_le hκ r).trans hnr) ((abs_apply_le hκ (F.J r)).trans hnJr)
    hC3

end Frame

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
