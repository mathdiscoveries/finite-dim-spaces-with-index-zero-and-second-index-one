/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Tools
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Scalar

/-! Primal face rigidity in a nonzero finite-dimensional real normed space with `n'(X) = 1`.
The face `F_h` defined below is `{y}`.

Let `y` be normal for a frame and `h = Q y`. If the face `{z ∈ B : h z = 1}` had a second point,
a functional `k` would take the values `±1` at two points `x⁺`, `x⁻` of the face, with `|k| ≤ 1`
on the face. The states `(x±, h)` and the key lemma of the frame make
`u = (x⁺ ⊗ Q (c y + σ Jy) + x⁻ ⊗ Q (c y - σ Jy)) / 2` vanish on `Z(X)`, so `n'(X) = 1` gives
`v(T_a) ≥ √(1 + a²)` for `T_a z = h(z) y + a k(z) Jy`. A state attaining `v(T_a)`, the scalar
lemma, the norm comparison and consequence (S) of Step 4 then give an inequality that fails for
the explicit small `δ` and `a` chosen below. Starting from the attaining state, we adjust the
signs using `z ↦ -z` and `(z, κ) ↦ (-z, -κ)`. The ball bounds and `κ (S z) = 0` survive these
changes even though `κ z` may change sign. We do not use Step 5(iii).
The helper lemmas live in `Frame.Step6`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Frame

namespace Step6

/-- Norms at most one and `f x = 1` make a state. -/
theorem isState_of {x : X} {f : StrongDual ℝ X} (hx : ‖x‖ ≤ 1) (hf : ‖f‖ ≤ 1)
    (h1 : f x = 1) : IsState x f := by
  have h := f.le_opNorm x
  rw [h1, norm_one] at h
  have h2 : ‖f‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
  have h3 : ‖f‖ * ‖x‖ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg f)
  exact ⟨le_antisymm hx (by linarith), le_antisymm hf (by linarith), h1⟩

/-- (G4): `f (T x) = 0` for a state `(x, f)` and `T ∈ Z(X)`. -/
theorem apply_eq_zero {x : X} {f : StrongDual ℝ X} (h : IsState x f) {T : X →L[ℝ] X}
    (hT : T ∈ skewHermitian X) : f (T x) = 0 := by
  have hT' : numericalRadius T = 0 := hT
  have e := le_numericalRadius T h
  rw [hT'] at e
  exact abs_nonpos_iff.mp e

/-- On the face of `h = Q y`, `h (T x) = 0` for `T ∈ Z(X)`. -/
theorem Q_skew {F : Frame X} {y : X} (hy : F.IsNormal y) {x : X} (hx : ‖x‖ ≤ 1)
    (hx1 : F.Q y x = 1) {T : X →L[ℝ] X} (hT : T ∈ skewHermitian X) : F.Q y (T x) = 0 :=
  apply_eq_zero (isState_of hx (norm_Q_le hy hy.one hy.top) hx1) hT

/-- The key lemma on the face: `Q (Jy) (T x)` takes one value on the face of `h`. -/
theorem exists_Q_J {F : Frame X} {y : X} (hy : F.IsNormal y) {T : X →L[ℝ] X}
    (hT : T ∈ skewHermitian X) :
    ∃ d : ℝ, ∀ x, ‖x‖ ≤ 1 → F.Q y x = 1 → F.Q (J F y) (T x) = d := by
  obtain ⟨T', hT', c1, e⟩ := F.key y hy.top T hT
  refine ⟨-(F.ω⁻¹ * c1), fun x hx hx1 => ?_⟩
  have h0 : F.Q y (T' x) = 0 := Q_skew hy hx hx1 hT'
  have hs' : F.Q (T' y) x = -F.Q y (T' x) := F.skew T' hT' y x
  have hs := F.skew T hT (J F y) x
  have hJ : T (J F y) = F.ω⁻¹ • (T' y + c1 • y) := by rw [J, map_smul, e]
  rw [hJ] at hs
  simp only [map_smul, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    smul_eq_mul, hs', h0, hx1, neg_zero, zero_add, mul_one] at hs
  linarith

/-- `Q (c y + σ Jy) (p y + q Jy) = c p + σ q`. -/
theorem Q_rot_rot {F : Frame X} {y : X} (hy : F.IsNormal y) (c σ p q : ℝ) :
    F.Q (c • y + σ • J F y) (p • y + q • J F y) = c * p + σ * q := by
  have h1 := Q_y_J hy
  have h2 := Q_J_y hy
  have h3 := Q_J_J hy
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h1, h2, h3, hy.one]
  ring

/-- `c = 1/√(1 + a²)`, `σ = a/√(1 + a²)`. -/
theorem exists_rot_eq_sqrt (a : ℝ) :
    ∃ c σ : ℝ, c ^ 2 + σ ^ 2 = 1 ∧ c + a * σ = Real.sqrt (1 + a ^ 2) := by
  have h0 : 0 < 1 + a ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (1 + a ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr h0
  have hr2 : r ^ 2 = 1 + a ^ 2 := by rw [hr]; exact Real.sq_sqrt h0.le
  rw [← hr]
  refine ⟨r⁻¹, a * r⁻¹, ?_, ?_⟩
  · rw [show r⁻¹ ^ 2 + (a * r⁻¹) ^ 2 = (1 + a ^ 2) * r⁻¹ ^ 2 by ring, ← hr2, ← mul_pow,
      mul_inv_cancel₀ hr0.ne', one_pow]
  · rw [show r⁻¹ + a * (a * r⁻¹) = (1 + a ^ 2) * r⁻¹ by ring, ← hr2, sq, mul_assoc,
      mul_inv_cancel₀ hr0.ne', mul_one]

/-- **The lower bound of Step 6.** For `c² + σ² = 1`, `c + a σ ≤ v(T_a)`. -/
theorem add_mul_le [Nontrivial X] (hv : secondNumericalIndex X = 1) {F : Frame X} {y : X}
    (hy : F.IsNormal y) {xp xm : X} (hxp : ‖xp‖ ≤ 1) (hxm : ‖xm‖ ≤ 1)
    (hxp1 : F.Q y xp = 1) (hxm1 : F.Q y xm = 1) {k : StrongDual ℝ X} (hkp : k xp = 1)
    (hkm : k xm = -1) {a : ℝ} {T : X →L[ℝ] X}
    (hT : ∀ x, T x = F.Q y x • y + (a * k x) • J F y) {c σ : ℝ} (hcs : c ^ 2 + σ ^ 2 = 1) :
    c + a * σ ≤ numericalRadius T := by
  have hcs' : c ^ 2 + (-σ) ^ 2 = 1 := by rw [neg_sq]; exact hcs
  have hf1 := norm_Q_le hy (Q_rot hy hcs) (isTop_rot hy c σ)
  have hf2 := norm_Q_le hy (Q_rot hy hcs') (isTop_rot hy c (-σ))
  have hZ : ∀ S ∈ skewHermitian X,
      F.Q (c • y + σ • J F y) (S xp) + F.Q (c • y + (-σ) • J F y) (S xm) = 0 := by
    intro S hS
    obtain ⟨d, hd⟩ := exists_Q_J hy hS
    have hp := Q_skew hy hxp hxp1 hS
    have hm := Q_skew hy hxm hxm1 hS
    have hp' := hd xp hxp hxp1
    have hm' := hd xm hxm hxm1
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hp, hm, hp', hm']
    ring
  have h := half_add_le_numericalRadius hv hxp hxm hf1 hf2 hZ T
  rw [hT, hT, hxp1, hxm1, hkp, hkm, Q_rot_rot hy, Q_rot_rot hy] at h
  linarith

/-- Two points of a face `{w ∈ B : h w = 1}` give `k` with `k x± = ±1` and `|k| ≤ 1` on it. -/
theorem exists_face_sep [FiniteDimensional ℝ X] (h : StrongDual ℝ X) {z₁ z₂ : X}
    (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) (h₁ : h z₁ = 1) (h₂ : h z₂ = 1) (hne : z₁ ≠ z₂) :
    ∃ (k : StrongDual ℝ X) (xp xm : X), ‖xp‖ ≤ 1 ∧ ‖xm‖ ≤ 1 ∧ h xp = 1 ∧ h xm = 1 ∧
      k xp = 1 ∧ k xm = -1 ∧ ∀ w, ‖w‖ ≤ 1 → h w = 1 → |k w| ≤ 1 := by
  set K := Metric.closedBall (0 : X) 1 ∩ {w | h w = 1}
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : X) 1).inter_right (isClosed_eq h.continuous continuous_const)
  have mem : ∀ w, ‖w‖ ≤ 1 → h w = 1 → w ∈ K := fun w hw hw1 =>
    ⟨mem_closedBall_zero_iff.mpr hw, hw1⟩
  obtain ⟨k0, -, hk0⟩ :=
    exists_dual_eq_one (z₁ - z₂) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  obtain ⟨xp, hxp, hmax⟩ := hKc.exists_isMaxOn ⟨z₁, mem z₁ hz₁ h₁⟩ k0.continuous.continuousOn
  obtain ⟨xm, hxm, hmin⟩ := hKc.exists_isMinOn ⟨z₁, mem z₁ hz₁ h₁⟩ k0.continuous.continuousOn
  have hle : ∀ w, ‖w‖ ≤ 1 → h w = 1 → k0 xm ≤ k0 w ∧ k0 w ≤ k0 xp := fun w hw hw1 =>
    ⟨hmin (mem w hw hw1), hmax (mem w hw hw1)⟩
  have hd : 0 < k0 xp - k0 xm := by
    have e1 := (hle z₁ hz₁ h₁).2
    have e2 := (hle z₂ hz₂ h₂).1
    have e3 : 0 < k0 (z₁ - z₂) := by
      rw [hk0]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [map_sub] at e3
    linarith
  have hxpK : ‖xp‖ ≤ 1 ∧ h xp = 1 := ⟨mem_closedBall_zero_iff.mp hxp.1, hxp.2⟩
  have hxmK : ‖xm‖ ≤ 1 ∧ h xm = 1 := ⟨mem_closedBall_zero_iff.mp hxm.1, hxm.2⟩
  have happ : ∀ w, h w = 1 →
      ((k0 xp - k0 xm)⁻¹ • ((2 : ℝ) • k0 - (k0 xm + k0 xp) • h)) w =
        (k0 xp - k0 xm)⁻¹ * (2 * k0 w - (k0 xm + k0 xp)) := fun w hw => by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, hw,
      mul_one]
  refine ⟨(k0 xp - k0 xm)⁻¹ • ((2 : ℝ) • k0 - (k0 xm + k0 xp) • h), xp, xm, hxpK.1, hxmK.1,
    hxpK.2, hxmK.2, ?_, ?_, ?_⟩
  · rw [happ xp hxpK.2, show 2 * k0 xp - (k0 xm + k0 xp) = k0 xp - k0 xm by ring,
      inv_mul_cancel₀ hd.ne']
  · rw [happ xm hxmK.2, show 2 * k0 xm - (k0 xm + k0 xp) = -(k0 xp - k0 xm) by ring, mul_neg,
      inv_mul_cancel₀ hd.ne']
  · intro w hw hw1
    obtain ⟨l, u⟩ := hle w hw hw1
    rw [happ w hw1, abs_mul, abs_inv, abs_of_pos hd, inv_mul_le_iff₀ hd, mul_one, abs_le]
    constructor <;> linarith

/-- The two sign replacements `z ↦ -z` and `(z, κ) ↦ (-z, -κ)` (remark after D3). -/
theorem exists_flip {F : Frame X} {y : X} {k : StrongDual ℝ X} {a r : ℝ} {z : X}
    {κ : StrongDual ℝ X} (hz : ‖z‖ ≤ 1) (hκ : ‖κ‖ ≤ 1) (hSz : κ (F.S z) = 0)
    (hr : r ≤ |F.Q y z * κ y + a * k z * κ (J F y)|) :
    ∃ z' : X, ∃ κ' : StrongDual ℝ X, ‖z'‖ ≤ 1 ∧ ‖κ'‖ ≤ 1 ∧ κ' (F.S z') = 0 ∧
      0 ≤ F.Q y z' ∧ r ≤ F.Q y z' * κ' y + a * k z' * κ' (J F y) := by
  have hz' : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hκ' : ‖-κ‖ ≤ 1 := by rwa [norm_neg]
  have s1 : (-κ) (F.S z) = 0 := by simp only [ContinuousLinearMap.neg_apply, hSz, neg_zero]
  have s2 : κ (F.S (-z)) = 0 := by simp only [map_neg, hSz, neg_zero]
  have s3 : (-κ) (F.S (-z)) = 0 := by
    simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg, hSz]
  rcases abs_cases (F.Q y z * κ y + a * k z * κ (J F y)) with ⟨hg, -⟩ | ⟨hg, -⟩ <;>
    rcases le_total 0 (F.Q y z) with hp | hp
  · exact ⟨z, κ, hz, hκ, hSz, hp, hr.trans_eq hg⟩
  · refine ⟨-z, -κ, hz', hκ', s3, ?_, ?_⟩ <;>
      simp only [map_neg, ContinuousLinearMap.neg_apply] <;> linarith
  · refine ⟨z, -κ, hz, hκ', s1, hp, ?_⟩
    simp only [ContinuousLinearMap.neg_apply]
    linarith
  · refine ⟨-z, κ, hz', hκ, s2, ?_, ?_⟩ <;> simp only [map_neg] <;> linarith

/-- Consequence (S) at a near-maximizer, with the norm comparison `‖x‖ ≤ M |x|_Q`:
`ε (ω |κ (Jy)| - M ω |P z - y|_Q) ≤ (1 - κ y) + M |P z - y|_Q`. -/
theorem eps_le {F : Frame X} {y : X} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖x‖ ≤ M * Real.sqrt (F.Q x x)) {z : X} (hz : ‖z‖ ≤ 1) {κ : StrongDual ℝ X}
    (hκ : ‖κ‖ ≤ 1) (hSz : κ (F.S z) = 0) :
    F.ε * (F.ω * |κ (J F y)| - M * F.ω * Real.sqrt (F.Q (F.Pr z - y) (F.Pr z - y))) ≤
      (1 - κ y) + M * Real.sqrt (F.Q (F.Pr z - y) (F.Pr z - y)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = F.Pr z - y := ⟨_, rfl⟩
  rw [← hw]
  have hC := F.eps_abs_le hz hκ hSz
  have hPz : F.Pr z = y + w := by rw [hw]; abel
  have hSy : F.S y = F.ω • J F y := by
    rw [J, smul_smul, mul_inv_cancel₀ F.hω.ne', one_smul]
  rw [hPz] at hC
  simp only [map_add] at hC
  rw [hSy, map_smul, smul_eq_mul] at hC
  have h1 : ‖w‖ ≤ M * Real.sqrt (F.Q w w) := hM w
  have hb : Real.sqrt (F.Q (F.S w) (F.S w)) ≤ F.ω * Real.sqrt (F.Q w w) := by
    calc Real.sqrt (F.Q (F.S w) (F.S w)) ≤ Real.sqrt (F.ω ^ 2 * F.Q w w) :=
          Real.sqrt_le_sqrt (F.bound w)
      _ = F.ω * Real.sqrt (F.Q w w) := by
          rw [Real.sqrt_mul (sq_nonneg F.ω), Real.sqrt_sq F.hω.le]
  have h2 : ‖F.S w‖ ≤ M * (F.ω * Real.sqrt (F.Q w w)) :=
    (hM (F.S w)).trans (mul_le_mul_of_nonneg_left hb hM0)
  have h3 := abs_apply_le hκ w
  have h4 := abs_apply_le hκ (F.S w)
  have h5 : |F.ω * κ (J F y)| ≤ |F.ω * κ (J F y) + κ (F.S w)| + |κ (F.S w)| := by
    calc |F.ω * κ (J F y)| = |(F.ω * κ (J F y) + κ (F.S w)) + -κ (F.S w)| := by
          congr 1; ring
      _ ≤ |F.ω * κ (J F y) + κ (F.S w)| + |-κ (F.S w)| := abs_add_le _ _
      _ = |F.ω * κ (J F y) + κ (F.S w)| + |κ (F.S w)| := by rw [abs_neg]
  rw [abs_mul, abs_of_pos F.hω] at h5
  have h6 : F.ω * |κ (J F y)| - M * F.ω * Real.sqrt (F.Q w w) ≤
      |F.ω * κ (J F y) + κ (F.S w)| := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 F.hε.le
  have h8 := (abs_le.mp (h3.trans h1)).1
  linarith

/-- Some `a > 0` lies below four positive numbers. -/
theorem exists_pos_le {b₁ b₂ b₃ b₄ : ℝ} (h₁ : 0 < b₁) (h₂ : 0 < b₂) (h₃ : 0 < b₃)
    (h₄ : 0 < b₄) : ∃ a, 0 < a ∧ a ≤ b₁ ∧ a ≤ b₂ ∧ a ≤ b₃ ∧ a ≤ b₄ :=
  ⟨min (min b₁ b₂) (min b₃ b₄), lt_min (lt_min h₁ h₂) (lt_min h₃ h₄),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

/-- The choice of `δ`: `δ ≤ 1/16` and `256 K² δ ≤ E²`. -/
theorem exists_delta {E K : ℝ} (hE : 0 < E) (hK : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ 256 * K ^ 2 * δ ≤ E ^ 2 := by
  have hK2 : 0 < 256 * K ^ 2 := mul_pos (by norm_num) (pow_pos hK 2)
  obtain ⟨δ, hδ, h1, h2, -, -⟩ := exists_pos_le (b₁ := 1 / 16) (b₂ := E ^ 2 / (256 * K ^ 2))
    (b₃ := 1) (b₄ := 1) (by norm_num) (div_pos (pow_pos hE 2) hK2) one_pos one_pos
  refine ⟨δ, hδ, h1, ?_⟩
  have := (le_div_iff₀ hK2).mp h2
  linarith

/-- The choice of `a`, after `δ` and `ζ0`: `a ≤ 1/2`, `a n ≤ min (1/2) ζ0`, `9 a ≤ E`,
`4 K a ≤ E`. -/
theorem exists_small {E K ζ0 n : ℝ} (hE : 0 < E) (hK : 0 < K) (hζ0 : 0 < ζ0) (hn : 0 ≤ n) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ a * n ≤ 1 / 2 ∧ a * n ≤ ζ0 ∧ 9 * a ≤ E ∧ 4 * K * a ≤ E := by
  have hm : 0 < min (1 / 2) ζ0 := lt_min (by norm_num) hζ0
  have hn1 : 0 < n + 1 := by linarith
  have h4K : 0 < 4 * K := by linarith
  obtain ⟨a, ha, h1, h2, h3, h4⟩ := exists_pos_le (b₁ := 1 / 2) (b₂ := E / 9)
    (b₃ := E / (4 * K)) (b₄ := min (1 / 2) ζ0 / (n + 1)) (by norm_num) (by linarith)
    (div_pos hE h4K) (div_pos hm hn1)
  have e2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 9)).mp h2
  have e3 := (le_div_iff₀ h4K).mp h3
  have e4 := (le_div_iff₀ hn1).mp h4
  have m1 : min (1 / 2) ζ0 ≤ 1 / 2 := min_le_left _ _
  have m2 : min (1 / 2) ζ0 ≤ ζ0 := min_le_right _ _
  exact ⟨a, ha, h1, by linarith, by linarith, by linarith, by linarith⟩

/-- The final contradiction, in `E = ε ω` and `K = M (1 + ε ω)`. -/
theorem step6_final {E K a δ t : ℝ} (hE : 0 < E) (hK : 0 ≤ K) (ha : 0 < a)
    (h4 : 4 * K * a ≤ E) (h256 : 256 * K ^ 2 * δ ≤ E ^ 2) (h9 : 9 * a ≤ E)
    (ht2 : t ^ 2 ≤ a ^ 2 * (a ^ 2 + 16 * δ)) (hB : E * a / 2 ≤ 9 / 8 * a ^ 2 + K * t) :
    False := by
  have h9' : a * (9 * a) ≤ a * E := mul_le_mul_of_nonneg_left h9 ha.le
  have hKt : 3 / 8 * (E * a) ≤ K * t := by linarith
  have hu : 0 ≤ 3 / 8 * (E * a) := mul_nonneg (by norm_num) (mul_pos hE ha).le
  have hsq : 3 / 8 * (E * a) * (3 / 8 * (E * a)) ≤ K * t * (K * t) :=
    mul_le_mul hKt hKt hu (hu.trans hKt)
  have h2 : K ^ 2 * t ^ 2 ≤ K ^ 2 * (a ^ 2 * (a ^ 2 + 16 * δ)) :=
    mul_le_mul_of_nonneg_left ht2 (sq_nonneg K)
  have hKa0 : 0 ≤ K * a := mul_nonneg hK ha.le
  have hKa : K * a * (K * a) ≤ E / 4 * (E / 4) :=
    mul_le_mul (by linarith) (by linarith) hKa0 (by linarith)
  have h3 : a ^ 2 * (K * a * (K * a)) ≤ a ^ 2 * (E / 4 * (E / 4)) :=
    mul_le_mul_of_nonneg_left hKa (sq_nonneg a)
  have h5 : a ^ 2 * (16 * K ^ 2 * δ) ≤ a ^ 2 * (E ^ 2 / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
  have hEa : 0 < E * a * (E * a) := mul_pos (mul_pos hE ha) (mul_pos hE ha)
  linarith

/-- The scalar end of D3 (the constants of (‡) made explicit). -/
theorem step6_scalar {ε ω M a δ A ζ θ t : ℝ} (hε : 0 < ε) (hω : 0 < ω) (hM : 0 ≤ M)
    (ha : 0 < a) (hA : A ≤ 9 / 8 * a ^ 2) (hθ : a / 2 ≤ |θ|) (ht2 : t ^ 2 ≤ 2 * ζ)
    (hζ : ζ ≤ a ^ 2 * (a ^ 2 / 2 + 8 * δ))
    (hC : ε * (ω * |θ| - M * ω * t) ≤ A + M * t) (h9 : 9 * a ≤ ε * ω)
    (h4 : 4 * (M * (1 + ε * ω)) * a ≤ ε * ω)
    (h256 : 256 * (M * (1 + ε * ω)) ^ 2 * δ ≤ (ε * ω) ^ 2) : False := by
  have hE : 0 < ε * ω := mul_pos hε hω
  have h1 : ε * ω * (a / 2) ≤ ε * ω * |θ| := mul_le_mul_of_nonneg_left hθ hE.le
  exact step6_final (E := ε * ω) (K := M * (1 + ε * ω)) (t := t) hE
    (mul_nonneg hM (by linarith)) ha h4 h256 h9 (by linarith) (by linarith)

/-- **The upper bound of Step 6.** A pair `(z, κ)` with `z ∈ B`, `κ ∈ B*`, `κ (S z) = 0`,
`h z ≥ 0` and `h(z) κ(y) + a k(z) κ(Jy) ≥ √(1 + a²)` does not exist for the chosen constants. -/
theorem upper_false [FiniteDimensional ℝ X] {F : Frame X} {y : X} (hy : F.IsNormal y)
    {k : StrongDual ℝ X} {M a δ ζ0 : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖x‖ ≤ M * Real.sqrt (F.Q x x)) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hak : a * ‖k‖ ≤ 1 / 2) (hakζ : a * ‖k‖ ≤ ζ0) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 16)
    (hface : ∀ z, ‖z‖ ≤ 1 → 1 - ζ0 ≤ F.Q y z → |k z| ≤ 1 + δ)
    (h9 : 9 * a ≤ F.ε * F.ω) (h4 : 4 * (M * (1 + F.ε * F.ω)) * a ≤ F.ε * F.ω)
    (h256 : 256 * (M * (1 + F.ε * F.ω)) ^ 2 * δ ≤ (F.ε * F.ω) ^ 2)
    {z : X} (hz : ‖z‖ ≤ 1) {κ : StrongDual ℝ X} (hκ : ‖κ‖ ≤ 1) (hSz : κ (F.S z) = 0)
    (hpos : 0 ≤ F.Q y z)
    (hbig : Real.sqrt (1 + a ^ 2) ≤ F.Q y z * κ y + a * k z * κ (J F y)) : False := by
  have hu1 : F.Q y z ≤ 1 := Q_le_one_of_isTop hy hy.top hy.one.le hz
  have hκy : κ y ≤ 1 := apply_le_one hκ hy.norm.le
  have hdual := dual_sq_add_sq_le_one hy hκ
  have hθ1 : |κ (J F y)| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (κ y)])
  have hkz : |k z| ≤ ‖k‖ := by
    have e := k.le_opNorm z
    rw [Real.norm_eq_abs] at e
    exact e.trans (mul_le_of_le_one_right (norm_nonneg k) hz)
  have hprod : |k z * κ (J F y)| ≤ ‖k‖ := by
    rw [abs_mul]
    calc |k z| * |κ (J F y)| ≤ ‖k‖ * 1 := mul_le_mul hkz hθ1 (abs_nonneg _) (norm_nonneg _)
      _ = ‖k‖ := mul_one _
  have hup : a * (k z * κ (J F y)) ≤ a * ‖k‖ :=
    mul_le_mul_of_nonneg_left (abs_le.mp hprod).2 ha.le
  have hs1 : 1 ≤ Real.sqrt (1 + a ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
  have hp1 : 1 - a * ‖k‖ ≤ F.Q y z * κ y := by linarith
  have hκpos : 0 < κ y := by
    by_contra hc
    have hc' : κ y ≤ 0 := not_lt.mp hc
    have := mul_le_mul_of_nonneg_left hc' hpos
    linarith
  have hζ1 : F.Q y z * κ y ≤ F.Q y z := mul_le_of_le_one_right hpos hκy
  have hA1 : F.Q y z * κ y ≤ κ y := mul_le_of_le_one_left hκpos.le hu1
  have hkz' : |k z| ≤ 1 + δ := hface z hz (by linarith)
  have hθ2 : κ (J F y) ^ 2 ≤ 2 * (1 - κ y) := by nlinarith [sq_nonneg (1 - κ y)]
  obtain ⟨hA, hζ, hθa, -⟩ := scalar_bound (p := 1 - κ y) (q := 1 - F.Q y z)
    (t := κ (J F y)) (τ := k z) ha ha2 hδ0 hδ (by linarith) (by linarith) (by linarith)
    (by linarith) hkz' hθ2 (hbig.trans_eq (by ring))
  have ht2 : Real.sqrt (F.Q (F.Pr z - y) (F.Pr z - y)) ^ 2 ≤ 2 * (1 - F.Q y z) := by
    rw [Real.sq_sqrt (F.nonneg _)]
    exact Q_pr_sub hy hz
  exact step6_scalar F.hε F.hω hM0 ha hA hθa ht2 hζ (eps_le (y := y) hM0 hM hz hκ hSz) h9 h4
    h256

end Step6

/-- **Step 6** (route D3). In a nonzero finite-dimensional real normed space with `n'(X) = 1`,
if `y` is normal for a frame, the face of `h = Q y` is `{y}`. -/
theorem eq_of_Q_eq_one [FiniteDimensional ℝ X] [Nontrivial X]
    (hv : secondNumericalIndex X = 1) (F : Frame X) {y : X} (hy : F.IsNormal y)
    {z : X} (hz : ‖z‖ ≤ 1) (hz1 : F.Q y z = 1) : z = y := by
  by_contra hne
  obtain ⟨k, xp, xm, hxp, hxm, hxp1, hxm1, hkp, hkm, hk⟩ :=
    Step6.exists_face_sep (F.Q y) hz hy.norm.le hz1 hy.one hne
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_sqrt_Q F.posForm
  have hM' : ∀ x, ‖x‖ ≤ M * Real.sqrt (F.Q x x) := hM
  have hE : 0 < F.ε * F.ω := mul_pos F.hε F.hω
  have hK : 0 < M * (1 + F.ε * F.ω) := mul_pos hM0 (by linarith)
  obtain ⟨δ, hδ0, hδ, h256⟩ := Step6.exists_delta hE hK
  obtain ⟨ζ0, hζ0, hface⟩ := exists_nhds_face (isCompact_closedBall (0 : X) 1)
    (F.Q y).continuous k.continuous
    (fun w hw => Q_le_one_of_isTop hy hy.top hy.one.le (mem_closedBall_zero_iff.mp hw))
    (fun w hw hw1 => hk w (mem_closedBall_zero_iff.mp hw) hw1) hδ0
  obtain ⟨a, ha, ha2, hak, hakζ, h9, h4⟩ := Step6.exists_small hE hK hζ0 (norm_nonneg k)
  obtain ⟨T, hT⟩ : ∃ T : X →L[ℝ] X, ∀ x, T x = F.Q y x • y + (a * k x) • J F y :=
    ⟨(F.Q y).smulRight y + (a • k).smulRight (J F y), fun x => by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]⟩
  obtain ⟨c, σ, hcs, hcσ⟩ := Step6.exists_rot_eq_sqrt a
  have hlow := Step6.add_mul_le hv hy hxp hxm hxp1 hxm1 hkp hkm hT hcs
  rw [hcσ] at hlow
  obtain ⟨z0, κ0, hst, heq⟩ := exists_state_eq_numericalRadius T
  have hS0 : κ0 (F.S z0) = 0 := Step6.apply_eq_zero hst F.hS
  have hgz : κ0 (T z0) = F.Q y z0 * κ0 y + a * k z0 * κ0 (J F y) := by
    simp only [hT, map_add, map_smul, smul_eq_mul]
  rw [hgz] at heq
  obtain ⟨z1, κ1, hz1', hκ1, hS1, hp1, hb1⟩ :=
    Step6.exists_flip hst.1.le hst.2.1.le hS0 (hlow.trans heq.ge)
  exact Step6.upper_false hy hM0.le hM' ha ha2 hak hakζ hδ0.le hδ
    (fun w hw hw1 => hface w (mem_closedBall_zero_iff.mpr hw) hw1) h9 h4 h256 hz1' hκ1 hS1
    hp1 hb1

end Frame

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
