/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Rotation
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.EuclideanBall
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Tactic.Module

/-! The top-space normal frame: the vector `y` and the functionals `h`, `h'`.

A `Frame` bundles what Steps 2 to 4 provide: an `Iso`-invariant inner product `Q` for which
`Z(X)` is skew, an operator `S ∈ Z(X)` of top frequency `ω` with the key lemma on its top
space `W = {x : S² x = -ω² x}`, and the contractive maps `P` and `P ± ε S (1 - P)` of Step 4.
In finite dimension, given a nonzero vector in `W`, choose `y` maximizing `Q(x,x)` on `B ∩ W`
and scale `Q` so that `Q y y = 1`. Then `Jy = ω⁻¹ S y` is a `Q`-unit vector orthogonal to `y`,
the rotations `c y + σ Jy` with `c² + σ² = 1` are images of `y` under isometries, and the
functionals `h = Q y` and `h' = Q (Jy)` satisfy `h² + h'² ≤ 1` on `B`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (X) in
/-- What Steps 2 to 4 provide. -/
structure Frame where
  /-- The invariant inner product. -/
  Q : X →L[ℝ] X →L[ℝ] ℝ
  symm : ∀ x y, Q x y = Q y x
  pos : ∀ x, x ≠ 0 → 0 < Q x x
  inv : ∀ g ∈ isometries X, ∀ x y, Q (g x) (g y) = Q x y
  skew : ∀ T ∈ skewHermitian X, ∀ x y, Q (T x) y = -Q x (T y)
  /-- The operator of top frequency. -/
  S : X →L[ℝ] X
  hS : S ∈ skewHermitian X
  /-- The top frequency. -/
  ω : ℝ
  hω : 0 < ω
  bound : ∀ x, Q (S x) (S x) ≤ ω ^ 2 * Q x x
  key : ∀ x, S (S x) = -(ω ^ 2) • x → ∀ T ∈ skewHermitian X,
    ∃ T' ∈ skewHermitian X, ∃ c : ℝ, T (S x) = T' x + c • x
  /-- The projection onto the top space. -/
  Pr : X →ₗ[ℝ] X
  /-- The constant of Step 4. -/
  ε : ℝ
  hε : 0 < ε
  pr_top : ∀ z, S (S (Pr z)) = -(ω ^ 2) • Pr z
  pr_orth : ∀ z w, S (S w) = -(ω ^ 2) • w → Q (z - Pr z) w = 0
  pr_norm : ∀ z, ‖Pr z‖ ≤ ‖z‖
  pr_add : ∀ z, ‖Pr z + ε • S (z - Pr z)‖ ≤ ‖z‖
  pr_sub : ∀ z, ‖Pr z - ε • S (z - Pr z)‖ ≤ ‖z‖

/-- `cos θ = c`, `sin θ = σ` for some `θ` when `c² + σ² = 1`. -/
theorem exists_angle {c σ : ℝ}
    (hcs : c ^ 2 + σ ^ 2 = 1) : ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = σ := by
  set z : ℂ := ⟨c, σ⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show c * c + σ * σ = 1 by nlinarith,
      Real.sqrt_one]
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  exact ⟨Complex.arg z, by rw [Complex.cos_arg hz0, hz, div_one],
    by rw [Complex.sin_arg, hz, div_one]⟩

namespace Frame

variable (F : Frame X)

/-- The top space `W`. -/
def IsTop (x : X) : Prop := F.S (F.S x) = -(F.ω ^ 2) • x

theorem nonneg (x : X) : 0 ≤ F.Q x x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (F.pos x h).le

theorem Q_S_self (x : X) : F.Q (F.S x) x = 0 := by
  have h := F.skew F.S F.hS x x
  rw [F.symm x (F.S x)] at h
  linarith

theorem Q_self_S (x : X) : F.Q x (F.S x) = 0 := by
  rw [F.symm]; exact F.Q_S_self x

theorem Q_S_S {x : X} (hx : F.IsTop x) : F.Q (F.S x) (F.S x) = F.ω ^ 2 * F.Q x x := by
  rw [F.skew F.S F.hS x (F.S x)]
  unfold IsTop at hx
  rw [hx, map_smul, smul_eq_mul]
  ring

theorem isTop_S {x : X} (hx : F.IsTop x) : F.IsTop (F.S x) := by
  unfold IsTop at *
  rw [hx, map_smul]

theorem isTop_comb {x w : X} (hx : F.IsTop x) (hw : F.IsTop w) (c d : ℝ) :
    F.IsTop (c • x + d • w) := by
  unfold IsTop at *
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hx, hw]
  module

theorem isTop_pr (z : X) : F.IsTop (F.Pr z) := F.pr_top z

theorem Q_pr {z w : X} (hw : F.IsTop w) : F.Q w (F.Pr z) = F.Q w z := by
  have h := F.pr_orth z w hw
  rw [map_sub, ContinuousLinearMap.sub_apply, sub_eq_zero] at h
  rw [F.symm w, F.symm w, h]

/-- Scaling `Q` by a positive constant. -/
noncomputable def scale (c : ℝ) (hc : 0 < c) : Frame X where
  Q := c • F.Q
  symm x y := by simp only [ContinuousLinearMap.smul_apply, F.symm x y]
  pos x hx := by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact mul_pos hc (F.pos x hx)
  inv g hg x y := by simp only [ContinuousLinearMap.smul_apply, F.inv g hg x y]
  skew T hT x y := by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, F.skew T hT x y]
    ring
  S := F.S
  hS := F.hS
  ω := F.ω
  hω := F.hω
  bound x := by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (F.bound x) hc.le
    linarith
  key := F.key
  Pr := F.Pr
  ε := F.ε
  hε := F.hε
  pr_top := F.pr_top
  pr_orth z w hw := by
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, F.pr_orth z w hw, mul_zero]
  pr_norm := F.pr_norm
  pr_add := F.pr_add
  pr_sub := F.pr_sub

/-- The normalized vector of Step 5. -/
structure IsNormal (y : X) : Prop where
  top : F.IsTop y
  norm : ‖y‖ = 1
  one : F.Q y y = 1
  max : ∀ x, F.IsTop x → ‖x‖ ≤ 1 → F.Q x x ≤ 1

theorem isClosed_isTop : IsClosed {x : X | F.IsTop x} :=
  isClosed_eq (F.S.continuous.comp F.S.continuous) (continuous_const.smul continuous_id)

theorem continuous_Q_self : Continuous fun x => F.Q x x :=
  F.Q.continuous.clm_apply continuous_id

/-- **Step 5.** In finite dimension, if the top space contains a nonzero vector, some `y` in it
is normal after scaling `Q`. -/
theorem exists_isNormal [FiniteDimensional ℝ X] (hW : ∃ x, x ≠ 0 ∧ F.IsTop x) :
    ∃ c : ℝ, ∃ hc : 0 < c, ∃ y, (F.scale c hc).IsNormal y := by
  obtain ⟨x0, hx0, hx0W⟩ := hW
  set K := Metric.closedBall (0 : X) 1 ∩ {x | F.IsTop x} with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 1).inter_right F.isClosed_isTop
  have hn0 : ‖x0‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  set x1 := ‖x0‖⁻¹ • x0 with hx1
  have hx1n : ‖x1‖ = 1 := by
    rw [hx1, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
  have hx1W : F.IsTop x1 := by
    have := F.isTop_comb hx0W hx0W ‖x0‖⁻¹ 0
    rwa [zero_smul, add_zero] at this
  have hx1K : x1 ∈ K := ⟨mem_closedBall_zero_iff.mpr hx1n.le, hx1W⟩
  obtain ⟨y, hyK, hmax⟩ := hKc.exists_isMaxOn ⟨x1, hx1K⟩ F.continuous_Q_self.continuousOn
  have hyB : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hyK.1
  have hyW : F.IsTop y := hyK.2
  have hmax' : ∀ x, F.IsTop x → ‖x‖ ≤ 1 → F.Q x x ≤ F.Q y y := fun x hx hxB =>
    hmax ⟨mem_closedBall_zero_iff.mpr hxB, hx⟩
  have hx1ne : x1 ≠ 0 := fun h => by rw [h, norm_zero] at hx1n; exact zero_ne_one hx1n
  have hpos : 0 < F.Q y y := lt_of_lt_of_le (F.pos x1 hx1ne) (hmax' x1 hx1W hx1n.le)
  have hy0 : y ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  -- `‖y‖ = 1`: otherwise `y / ‖y‖` is larger
  have hy1 : ‖y‖ = 1 := by
    refine le_antisymm hyB ?_
    by_contra hlt
    push_neg at hlt
    set y1 := ‖y‖⁻¹ • y with hy1def
    have hy1W : F.IsTop y1 := by
      have := F.isTop_comb hyW hyW ‖y‖⁻¹ 0
      rwa [zero_smul, add_zero] at this
    have hy1n : ‖y1‖ ≤ 1 := by
      rw [hy1def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny.ne']
    have hQ1 : F.Q y1 y1 = ‖y‖⁻¹ ^ 2 * F.Q y y := by
      rw [hy1def, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have hgt : 1 < ‖y‖⁻¹ ^ 2 := by
      have : 1 < ‖y‖⁻¹ := one_lt_inv₀ hny |>.mpr hlt
      nlinarith
    have := hmax' y1 hy1W hy1n
    rw [hQ1] at this
    nlinarith
  refine ⟨(F.Q y y)⁻¹, inv_pos.mpr hpos, y, ⟨hyW, hy1, ?_, fun x hx hxB => ?_⟩⟩
  · show ((F.Q y y)⁻¹ • F.Q) y y = 1
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      inv_mul_cancel₀ hpos.ne']
  · show ((F.Q y y)⁻¹ • F.Q) x x ≤ 1
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      inv_mul_le_iff₀ hpos, mul_one]
    exact hmax' x hx hxB

variable {F}

/-- `Jy = ω⁻¹ S y`. -/
noncomputable def J (F : Frame X) (y : X) : X := F.ω⁻¹ • F.S y

section Normal

variable {y : X} (hy : F.IsNormal y)
include hy

theorem isTop_J : F.IsTop (J F y) := by
  unfold J
  have := F.isTop_comb (F.isTop_S hy.top) (F.isTop_S hy.top) F.ω⁻¹ 0
  rwa [zero_smul, add_zero] at this

theorem Q_y_J : F.Q y (J F y) = 0 := by
  rw [J, map_smul, smul_eq_mul, F.Q_self_S, mul_zero]

theorem Q_J_y : F.Q (J F y) y = 0 := by
  rw [F.symm]; exact Q_y_J hy

theorem Q_J_J : F.Q (J F y) (J F y) = 1 := by
  rw [J, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    F.Q_S_S hy.top, hy.one]
  have := F.hω.ne'
  field_simp

/-- The rotations `c y + σ Jy` are images of `y` under isometries. -/
theorem exists_isometry_eq_rot [FiniteDimensional ℝ X] {c σ : ℝ} (hcs : c ^ 2 + σ ^ 2 = 1) :
    ∃ g ∈ isometries X, g y = c • y + σ • J F y := by
  obtain ⟨θ, hc, hs⟩ := exists_angle hcs
  refine ⟨NormedSpace.exp ((θ / F.ω) • F.S),
    exp_mem_isometries (smul_mem_skewHermitian _ F.hS), ?_⟩
  rw [exp_smul_apply_of_sq F.hω.ne' hy.top, div_mul_cancel₀ θ F.hω.ne', hc, hs, J, smul_smul,
    div_eq_mul_inv]

theorem norm_rot [FiniteDimensional ℝ X] {c σ : ℝ} (hcs : c ^ 2 + σ ^ 2 = 1) :
    ‖c • y + σ • J F y‖ = 1 := by
  obtain ⟨g, hg, e⟩ := exists_isometry_eq_rot hy hcs
  rw [← e, hg, hy.norm]

theorem isTop_rot (c σ : ℝ) : F.IsTop (c • y + σ • J F y) :=
  F.isTop_comb hy.top (isTop_J hy) c σ

theorem Q_rot {c σ : ℝ} (hcs : c ^ 2 + σ ^ 2 = 1) :
    F.Q (c • y + σ • J F y) (c • y + σ • J F y) = 1 := by
  have h1 := Q_y_J hy
  have h2 := Q_J_y hy
  have h3 := Q_J_J hy
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h1, h2, h3, hy.one]
  linarith

/-- On the top space, `Q w z ≤ 1` for `Q w w ≤ 1` and `z ∈ B`. -/
theorem Q_le_one_of_isTop {w : X} (hw : F.IsTop w) (hww : F.Q w w ≤ 1) {z : X} (hz : ‖z‖ ≤ 1) :
    F.Q w z ≤ 1 := by
  rw [← F.Q_pr hw]
  have hP : F.Q (F.Pr z) (F.Pr z) ≤ 1 := hy.max _ (F.isTop_pr z) ((F.pr_norm z).trans hz)
  have hcs := form_sq_le F.symm F.nonneg w (F.Pr z)
  have h0 := F.nonneg (F.Pr z)
  have h0' := F.nonneg w
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul hww hP h0 zero_le_one]

/-- Bessel for the orthonormal pair `y`, `Jy` in the top space, at `u = P z`. -/
theorem bessel (z : X) :
    F.Q y z ^ 2 + F.Q (J F y) z ^ 2 +
      F.Q (F.Pr z - F.Q y z • y - F.Q (J F y) z • J F y)
        (F.Pr z - F.Q y z • y - F.Q (J F y) z • J F y) = F.Q (F.Pr z) (F.Pr z) := by
  have hA : F.Q y (F.Pr z) = F.Q y z := F.Q_pr hy.top
  have hB : F.Q (J F y) (F.Pr z) = F.Q (J F y) z := F.Q_pr (isTop_J hy)
  have hA' : F.Q (F.Pr z) y = F.Q y z := by rw [F.symm, hA]
  have hB' : F.Q (F.Pr z) (J F y) = F.Q (J F y) z := by rw [F.symm, hB]
  have h1 := Q_y_J hy
  have h2 := Q_J_y hy
  have h3 := Q_J_J hy
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hA, hB, hA', hB', h1, h2, h3, hy.one]
  ring

theorem sq_add_sq_le_one {z : X} (hz : ‖z‖ ≤ 1) : F.Q y z ^ 2 + F.Q (J F y) z ^ 2 ≤ 1 := by
  have h := bessel hy z
  have hr := F.nonneg (F.Pr z - F.Q y z • y - F.Q (J F y) z • J F y)
  have hP : F.Q (F.Pr z) (F.Pr z) ≤ 1 := hy.max _ (F.isTop_pr z) ((F.pr_norm z).trans hz)
  linarith

/-- `‖P z - y‖_Q² ≤ 2 (1 - h z)`. -/
theorem Q_pr_sub {z : X} (hz : ‖z‖ ≤ 1) :
    F.Q (F.Pr z - y) (F.Pr z - y) ≤ 2 * (1 - F.Q y z) := by
  have hA : F.Q y (F.Pr z) = F.Q y z := F.Q_pr hy.top
  have hA' : F.Q (F.Pr z) y = F.Q y z := by rw [F.symm, hA]
  have hP : F.Q (F.Pr z) (F.Pr z) ≤ 1 := hy.max _ (F.isTop_pr z) ((F.pr_norm z).trans hz)
  simp only [map_sub, ContinuousLinearMap.sub_apply, hA, hA', hy.one]
  linarith

theorem abs_Q_le {w : X} (hw : F.Q w w = 1) (hwT : F.IsTop w) (z : X) :
    |F.Q w z| ≤ ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz1 : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 := Q_le_one_of_isTop hy hwT hw.le hz1
  have h2 := Q_le_one_of_isTop hy hwT hw.le (z := -(‖z‖⁻¹ • z)) (by rwa [norm_neg])
  rw [map_smul, smul_eq_mul] at h1
  rw [map_neg, map_smul, smul_eq_mul] at h2
  have e : F.Q w z = ‖z‖ * (‖z‖⁻¹ * F.Q w z) := by field_simp
  rw [e, abs_mul, abs_norm]
  have hv : |‖z‖⁻¹ * F.Q w z| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
  calc ‖z‖ * |‖z‖⁻¹ * F.Q w z| ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hv hn.le
    _ = ‖z‖ := mul_one _

/-- `‖h‖ ≤ 1` and `‖h'‖ ≤ 1`. -/
theorem norm_Q_le {w : X} (hw : F.Q w w = 1) (hwT : F.IsTop w) : ‖F.Q w‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, Real.norm_eq_abs]; exact abs_Q_le hy hw hwT z

/-- `κ(y)² + κ(Jy)² ≤ 1` for `‖κ‖ ≤ 1`. -/
theorem dual_sq_add_sq_le_one [FiniteDimensional ℝ X] {κ : StrongDual ℝ X} (hκ : ‖κ‖ ≤ 1) :
    κ y ^ 2 + κ (J F y) ^ 2 ≤ 1 := by
  set r := Real.sqrt (κ y ^ 2 + κ (J F y) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = κ y ^ 2 + κ (J F y) ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le hr0 with h0 | hpos
  · rw [← h0] at hr2; linarith
  have hcs : (κ y / r) ^ 2 + (κ (J F y) / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)]
  have hn := norm_rot hy hcs
  have hle : κ ((κ y / r) • y + (κ (J F y) / r) • J F y) ≤ 1 := by
    calc _ ≤ |κ ((κ y / r) • y + (κ (J F y) / r) • J F y)| := le_abs_self _
      _ ≤ ‖κ‖ * ‖(κ y / r) • y + (κ (J F y) / r) • J F y‖ := by
          rw [← Real.norm_eq_abs]; exact κ.le_opNorm _
      _ ≤ 1 := by rw [hn, mul_one]; exact hκ
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
  have e : κ y / r * κ y + κ (J F y) / r * κ (J F y) = r := by
    field_simp
    nlinarith [hr2]
  rw [e] at hle
  nlinarith

end Normal

end Frame

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
