/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.QSpace
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Rotation
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Module
public import Mathlib.Topology.Order.Compact

/-! The operator `S` of top frequency and the key lemma on its maximal-frequency eigenspace.

* B1 (`lie_mem_skewHermitian`): `Z(X)` is closed under brackets. For an isometry `g = e^{tS}`
  with inverse `e^{-tS}`, a state `(x, f)` gives the state `(g⁻¹ x, f ∘ g)`, so `g S' g⁻¹ ∈ Z`;
  the derivative at `0` of `t ↦ e^{tS} S' e^{-tS}` is `[S, S']`, a limit of slopes in the closed
  subspace `Z`.
* B2: in finite dimension assume `Z(X) ≠ {0}` and take an inner product `Q` for which all
  operators in `Z(X)` are skew. Set `N(T) = Σᵢ Q (T bᵢ) (T bᵢ)` over a basis `b`. The ratio
  `Q (T x) (T x) / (N(T) Q(x,x))` over nonzero `T ∈ Z(X)` and `x ≠ 0` has a positive maximum
  `m` at `(S, x₀)`. Taking `ω > 0` with `ω² = m N(S)` gives `S² x₀ = -ω² x₀` (a positive
  semidefinite form vanishing at `x₀` vanishes against `x₀`).
* B4: first-order optimality of `S` in the direction `T ∈ Z`: `Q (S x) (T x) = c Q(x, x)` on
  `W = ker (S² + ω²)`.
* B5 (key lemma): for `x ∈ W` and `T ∈ Z`, `T (S x) ∈ Z x + ℝ x`. On `X × X` with
  `Q₂ = Q ⊕ Q`, the operator `𝒮 (v, v') = (S v - ω v', S v' + ω v)` is skew, and
  `ι T = (ω T x, T (S x))` satisfies `𝒮 (ι T) = ι [S, T]`. The spectral theorem for `𝒮²` on the
  invariant subspace `ι(Z)` reduces to eigenvectors `ι T` with `𝒮² ι T = μ ι T`, `μ ≤ 0`:
  for `μ = -ν² < 0` the vector `b = ω [S,T] x + ν T (S x)` has frequency `ω + ν > ω`, so it is
  `0`; for `μ = 0` first-order optimality puts `T (S x)` in `ℝ x`. -/

@[expose] public noncomputable section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Key

/-! ### Generic helpers -/

theorem sub_mem_skew {S T : X →L[ℝ] X} (hS : S ∈ skewHermitian X)
    (hT : T ∈ skewHermitian X) : S - T ∈ skewHermitian X := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ T]
  exact add_mem_skewHermitian hS (smul_mem_skewHermitian _ hT)

theorem form_nonneg (P : PosForm X) (x : X) : 0 ≤ P.Q x x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (P.pos x hx).le

theorem eq_zero_of_form_le (P : PosForm X) {x : X} (h : P.Q x x ≤ 0) : x = 0 := by
  by_contra hx
  exact absurd h (not_le.mpr (P.pos x hx))

theorem form_add_smul (P : PosForm X) (u w : X) (t : ℝ) :
    P.Q (u + t • w) (u + t • w) = P.Q u u + 2 * t * P.Q u w + t ^ 2 * P.Q w w := by
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  rw [P.symm w u]
  ring

theorem form_smul (P : PosForm X) (c : ℝ) (v : X) :
    P.Q (c • v) (c • v) = c ^ 2 * P.Q v v := by
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem norm_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- A real polynomial `d t + e t²` that is nonnegative everywhere has `d = 0`. -/
theorem eq_zero_of_forall_nonneg {d e : ℝ} (h : ∀ t : ℝ, 0 ≤ d * t + e * t ^ 2) : d = 0 := by
  by_contra hd
  have hk : 0 < |e| + 1 := by positivity
  obtain ⟨u, hu, hu1⟩ : ∃ u : ℝ, 0 < u ∧ (|e| + 1) * u = 1 :=
    ⟨(|e| + 1)⁻¹, inv_pos.mpr hk, mul_inv_cancel₀ hk.ne'⟩
  have h1 := h (-d * u)
  have h2 : e * u - 1 ≤ -u := by nlinarith [le_abs_self e]
  have h3 : d * (-d * u) + e * (-d * u) ^ 2 = d ^ 2 * u * (e * u - 1) := by ring
  have h4 : 0 < d ^ 2 * u :=
    mul_pos (lt_of_le_of_ne (sq_nonneg d) (Ne.symm (pow_ne_zero 2 hd))) hu
  rw [h3] at h1
  nlinarith [mul_pos h4 hu]

/-- Two quadratics with the same constant term, one below the other everywhere, have the same
linear coefficient. -/
theorem lin_coeff_eq {a b c b' c' : ℝ}
    (h : ∀ t : ℝ, a + b * t + c * t ^ 2 ≤ a + b' * t + c' * t ^ 2) : b = b' := by
  have := eq_zero_of_forall_nonneg (d := b' - b) (e := c' - c) fun t => by linarith [h t]
  linarith

/-- The scalar frequency-squeeze estimate. -/
theorem squeeze {ω ν A B : ℝ} (hω : 0 < ω) (hν : 0 < ν) (hA : 0 ≤ A)
    (h1 : (ω + ν) ^ 2 * B ≤ ω ^ 2 * A) (h2 : (-(ω + ν)) ^ 2 * A ≤ ω ^ 2 * B) : B ≤ 0 := by
  rw [neg_sq] at h2
  have hk : 0 < (ω + ν) ^ 2 - ω ^ 2 := by nlinarith [mul_pos hω hν]
  have hs : (A + B) * ((ω + ν) ^ 2 - ω ^ 2) ≤ 0 := by nlinarith
  by_contra hc
  push_neg at hc
  have := mul_pos (by linarith : 0 < A + B) hk
  linarith

/-! ### B1: conjugation by `e^{tS}` -/

/-- `e^{tS} T e^{-tS} ∈ Z` for `S, T ∈ Z`. -/
theorem conj_mem [FiniteDimensional ℝ X] {S T : X →L[ℝ] X} (hS : S ∈ skewHermitian X)
    (hT : T ∈ skewHermitian X) (t : ℝ) :
    NormedSpace.exp (t • S) * T * NormedSpace.exp ((-t) • S) ∈ skewHermitian X := by
  have hg := exp_mem_isometries (smul_mem_skewHermitian t hS)
  have hh := exp_mem_isometries (smul_mem_skewHermitian (-t) hS)
  have hgh := exp_smul_mul_exp_neg_smul S t
  show numericalRadius _ = 0
  refine le_antisymm (numericalRadius_le_of le_rfl fun x f hxf => ?_) (numericalRadius_nonneg _)
  have e : (f.comp (NormedSpace.exp (t • S))) (NormedSpace.exp ((-t) • S) x) = 1 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_apply, hgh,
      ContinuousLinearMap.one_apply, hxf.2.2]
  have hst : IsState (NormedSpace.exp ((-t) • S) x) (f.comp (NormedSpace.exp (t • S))) := by
    refine ⟨by rw [hh x, hxf.1], le_antisymm ?_ ?_, e⟩
    · calc ‖f.comp (NormedSpace.exp (t • S))‖ ≤ ‖f‖ * ‖NormedSpace.exp (t • S)‖ :=
            f.opNorm_comp_le _
        _ ≤ 1 := by
          rw [hxf.2.1, one_mul]
          exact norm_le_one_of_mem_isometries hg
    · have h1 := (f.comp (NormedSpace.exp (t • S))).le_opNorm (NormedSpace.exp ((-t) • S) x)
      rwa [e, hh x, hxf.1, norm_one, mul_one] at h1
  have h2 := le_numericalRadius T hst
  rw [show numericalRadius T = 0 from hT, ContinuousLinearMap.comp_apply] at h2
  rwa [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]

end Key

/-- **B1.** `Z(X)` is closed under the bracket `[S, S'] = S S' - S' S`. -/
theorem lie_mem_skewHermitian [FiniteDimensional ℝ X] {S S' : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) (hS' : S' ∈ skewHermitian X) :
    S * S' - S' * S ∈ skewHermitian X := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hE1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) S (0 : ℝ)
  have hE2 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • S))
      ((-1 : ℝ) • (NormedSpace.exp ((-0 : ℝ) • S) * S)) 0 :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) S (-0 : ℝ)).scomp 0 (hasDerivAt_neg 0)
  have hc := (hE1.mul_const S').fun_mul hE2
  have hD : HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • S) * S' * NormedSpace.exp ((-t) • S))
      (S * S' - S' * S) 0 := by
    refine hc.congr_deriv ?_
    simp only [neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, neg_one_smul,
      mul_neg]
    abel
  refine isClosed_skewHermitian.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hD)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [slope_def_module]
  exact smul_mem_skewHermitian _ (Key.sub_mem_skew (Key.conj_mem hS hS' t) (Key.conj_mem hS hS' 0))

namespace Key

/-! ### B2: the optimal `S` -/

/-- A Hilbert–Schmidt type form on operators, `Σᵢ Q (T bᵢ) (U bᵢ)` over a fixed basis. -/
def hsForm [FiniteDimensional ℝ X] (P : PosForm X) (T U : X →L[ℝ] X) : ℝ :=
  ∑ i, P.Q (T (Module.finBasis ℝ X i)) (U (Module.finBasis ℝ X i))

theorem hsForm_expand [FiniteDimensional ℝ X] (P : PosForm X) (T U : X →L[ℝ] X) (t : ℝ) :
    hsForm P (T + t • U) (T + t • U) =
      hsForm P T T + 2 * t * hsForm P T U + t ^ 2 * hsForm P U U := by
  simp only [hsForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    form_add_smul, Finset.sum_add_distrib, Finset.mul_sum]

theorem hsForm_smul [FiniteDimensional ℝ X] (P : PosForm X) (c : ℝ) (T : X →L[ℝ] X) :
    hsForm P (c • T) (c • T) = c ^ 2 * hsForm P T T := by
  simp only [hsForm, ContinuousLinearMap.smul_apply, form_smul, Finset.mul_sum]

theorem hsForm_nonneg [FiniteDimensional ℝ X] (P : PosForm X) (T : X →L[ℝ] X) :
    0 ≤ hsForm P T T :=
  Finset.sum_nonneg fun _ _ => form_nonneg P _

theorem hsForm_pos [FiniteDimensional ℝ X] (P : PosForm X) {T : X →L[ℝ] X} (hT : T ≠ 0) :
    0 < hsForm P T T := by
  rcases (hsForm_nonneg P T).lt_or_eq with h | h
  · exact h
  exfalso
  apply hT
  unfold hsForm at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => form_nonneg P _).mp h.symm
  have h1 : ∀ i, T (Module.finBasis ℝ X i) = 0 := fun i =>
    eq_zero_of_form_le P (h0 i (Finset.mem_univ i)).le
  apply ContinuousLinearMap.coe_injective
  refine (Module.finBasis ℝ X).ext fun i => ?_
  simp [h1 i]

theorem continuous_hsForm [FiniteDimensional ℝ X] (P : PosForm X) :
    Continuous fun T : X →L[ℝ] X => hsForm P T T := by
  unfold hsForm
  refine continuous_finset_sum _ fun i _ => ?_
  have h : Continuous fun T : X →L[ℝ] X => T (Module.finBasis ℝ X i) :=
    continuous_id.clm_apply continuous_const
  exact (P.Q.continuous.comp h).clm_apply h

/-- The ratio maximized in B2. -/
def ratio [FiniteDimensional ℝ X] (P : PosForm X) (p : (X →L[ℝ] X) × X) : ℝ :=
  P.Q (p.1 p.2) (p.1 p.2) / (hsForm P p.1 p.1 * P.Q p.2 p.2)

theorem ratio_smul [FiniteDimensional ℝ X] (P : PosForm X) (T : X →L[ℝ] X) (x : X) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ratio P (a • T, b • x) = ratio P (T, x) := by
  unfold ratio
  dsimp only
  rw [ContinuousLinearMap.smul_apply, map_smul T b x, smul_smul, form_smul, hsForm_smul,
    form_smul, show a ^ 2 * hsForm P T T * (b ^ 2 * P.Q x x) =
      (a * b) ^ 2 * (hsForm P T T * P.Q x x) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero ha hb))

/-- **B2.** In finite dimension with `Z ≠ {0}` and inner product `Q`, there are a nonzero
`S ∈ Z` and `m > 0` with `Q (T x) (T x) ≤ m N(T) Q(x, x)` for all `T ∈ Z` and all `x`,
with equality for `S` at some `x ≠ 0`. -/
theorem exists_optimal [FiniteDimensional ℝ X] (P : PosForm X)
    (hZ : ∃ S ∈ skewHermitian X, S ≠ 0) :
    ∃ S ∈ skewHermitian X, ∃ m : ℝ, 0 < m ∧ 0 < hsForm P S S ∧
      (∀ T ∈ skewHermitian X, ∀ x, P.Q (T x) (T x) ≤ m * hsForm P T T * P.Q x x) ∧
      ∃ x, x ≠ 0 ∧ P.Q (S x) (S x) = m * hsForm P S S * P.Q x x := by
  obtain ⟨T0, hT0, hT0ne⟩ := hZ
  obtain ⟨v0, hv0⟩ : ∃ v, T0 v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hT0ne (ContinuousLinearMap.ext h)
  have hv0ne : v0 ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  let K : Set ((X →L[ℝ] X) × X) :=
    (skewHermitian X ∩ Metric.sphere (0 : X →L[ℝ] X) 1) ×ˢ Metric.sphere (0 : X) 1
  have hK : IsCompact K :=
    ((isCompact_sphere _ _).inter_left isClosed_skewHermitian).prod (isCompact_sphere _ _)
  have hmemK : ∀ T ∈ skewHermitian X, T ≠ 0 → ∀ x : X, x ≠ 0 →
      (‖T‖⁻¹ • T, ‖x‖⁻¹ • x) ∈ K := fun T hT hT0 x hx =>
    Set.mk_mem_prod ⟨smul_mem_skewHermitian _ hT, mem_sphere_zero_iff_norm.mpr
      (norm_inv_smul hT0)⟩ (mem_sphere_zero_iff_norm.mpr (norm_inv_smul hx))
  have hne : ∀ p ∈ K, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    intro p hp
    have hT : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp (Set.mem_prod.mp hp).1.2
    have hv : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp (Set.mem_prod.mp hp).2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, norm_zero] at hT
      exact zero_ne_one hT
    · rw [h, norm_zero] at hv
      exact zero_ne_one hv
  have hden : ∀ p ∈ K, 0 < hsForm P p.1 p.1 * P.Q p.2 p.2 := fun p hp =>
    mul_pos (hsForm_pos P (hne p hp).1) (P.pos _ (hne p hp).2)
  have hc1 : Continuous fun p : (X →L[ℝ] X) × X => p.1 p.2 :=
    continuous_fst.clm_apply continuous_snd
  have hF : ContinuousOn (ratio P) K := by
    unfold ratio
    refine ContinuousOn.div₀ (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
      fun p hp => (hden p hp).ne'
    · exact (P.Q.continuous.comp hc1).clm_apply hc1
    · exact ((continuous_hsForm P).comp continuous_fst).mul
        ((P.Q.continuous.comp continuous_snd).clm_apply continuous_snd)
  obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨_, hmemK T0 hT0 hT0ne v0 hv0ne⟩ hF
  have hbound : ∀ T ∈ skewHermitian X, ∀ x,
      P.Q (T x) (T x) ≤ ratio P p * hsForm P T T * P.Q x x := by
    intro T hT x
    rcases eq_or_ne T 0 with rfl | hT0'
    · simp [hsForm]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have h1 : ratio P (‖T‖⁻¹ • T, ‖x‖⁻¹ • x) ≤ ratio P p :=
      isMaxOn_iff.mp hpmax _ (hmemK T hT hT0' x hx)
    rw [ratio_smul P T x (inv_ne_zero (norm_ne_zero_iff.mpr hT0'))
      (inv_ne_zero (norm_ne_zero_iff.mpr hx))] at h1
    have h2 : P.Q (T x) (T x) / (hsForm P T T * P.Q x x) ≤ ratio P p := h1
    rw [div_le_iff₀ (mul_pos (hsForm_pos P hT0') (P.pos x hx)), ← mul_assoc] at h2
    exact h2
  have hmpos : 0 < ratio P p := by
    have hpos0 := P.pos (T0 v0) hv0
    have hb0 := hbound T0 hT0 v0
    by_contra hle
    push_neg at hle
    nlinarith [mul_nonneg (hsForm_nonneg P T0) (form_nonneg P v0)]
  have heq : P.Q (p.1 p.2) (p.1 p.2) = ratio P p * hsForm P p.1 p.1 * P.Q p.2 p.2 := by
    rw [mul_assoc]
    unfold ratio
    rw [div_mul_cancel₀ _ (hden p hpK).ne']
  exact ⟨p.1, (Set.mem_prod.mp hpK).1.1, ratio P p, hmpos, hsForm_pos P (hne p hpK).1, hbound,
    p.2, (hne p hpK).2, heq⟩

/-- **B2(c).** Suppose `S` is skew for the inner product `Q` and `Q (S x) (S x) ≤ c Q(x, x)`
for all `x`. Equality at `x₀` forces `S² x₀ = -c x₀`. -/
theorem eigen_of_eq (P : PosForm X) {S : X →L[ℝ] X}
    (hSk : ∀ x y, P.Q (S x) y = -P.Q x (S y)) {ω2 : ℝ}
    (hb : ∀ x, P.Q (S x) (S x) ≤ ω2 * P.Q x x) {x0 : X}
    (h0 : P.Q (S x0) (S x0) = ω2 * P.Q x0 x0) : S (S x0) = -ω2 • x0 := by
  have key : ∀ w, P.Q (S x0) (S w) = ω2 * P.Q x0 w := by
    intro w
    have := lin_coeff_eq (a := ω2 * P.Q x0 x0) (b := 2 * P.Q (S x0) (S w))
      (c := P.Q (S w) (S w)) (b' := 2 * (ω2 * P.Q x0 w)) (c' := ω2 * P.Q w w) fun t => by
        have h := hb (x0 + t • w)
        rw [show S (x0 + t • w) = S x0 + t • S w by rw [map_add, map_smul], form_add_smul,
          form_add_smul] at h
        linarith [h0]
    linarith
  have hw : ∀ w, P.Q (S (S x0) + ω2 • x0) w = 0 := by
    intro w
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rw [hSk, key]
    ring
  have h1 := eq_zero_of_form_le P (hw _).le
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h1

/-! ### B4: first-order optimality -/

/-- **B4.** First-order optimality of `S` in the direction `T ∈ Z`, on `W = ker (S² + ω²)`. -/
theorem first_order [FiniteDimensional ℝ X] (P : PosForm X) {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) (hSk : ∀ x y, P.Q (S x) y = -P.Q x (S y)) {m ω : ℝ}
    (hbound : ∀ T ∈ skewHermitian X, ∀ x, P.Q (T x) (T x) ≤ m * hsForm P T T * P.Q x x)
    (hω2 : ω ^ 2 = m * hsForm P S S) {T : X →L[ℝ] X} (hT : T ∈ skewHermitian X) {x : X}
    (hx : S (S x) = -(ω ^ 2) • x) :
    P.Q (S x) (T x) = m * hsForm P S T * P.Q x x := by
  have hc : P.Q (S x) (S x) = m * hsForm P S S * P.Q x x := by
    rw [hSk, hx, map_smul, smul_eq_mul, ← hω2]
    ring
  have := lin_coeff_eq (a := P.Q (S x) (S x)) (b := 2 * P.Q (S x) (T x))
    (c := P.Q (T x) (T x)) (b' := 2 * (m * hsForm P S T * P.Q x x))
    (c' := m * hsForm P T T * P.Q x x) fun t => by
      have h := hbound (S + t • T) (add_mem_skewHermitian hS (smul_mem_skewHermitian t hT)) x
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, form_add_smul,
        hsForm_expand] at h
      linarith [hc]
  linarith

/-- Polarization of B4 on `W`. -/
theorem polar (P : PosForm X) {S T : X →L[ℝ] X} {ω c0 : ℝ}
    (hc0 : ∀ v, S (S v) = -(ω ^ 2) • v → P.Q (S v) (T v) = c0 * P.Q v v)
    {v w : X} (hv : S (S v) = -(ω ^ 2) • v) (hw : S (S w) = -(ω ^ 2) • w) :
    P.Q (S v) (T w) + P.Q (S w) (T v) = 2 * c0 * P.Q v w := by
  have h := hc0 (v + w) (by rw [map_add, map_add, hv, hw, smul_add])
  have h1 := hc0 v hv
  have h2 := hc0 w hw
  simp only [map_add, ContinuousLinearMap.add_apply] at h
  rw [P.symm w v] at h
  linarith

/-! ### A3: the spectral theorem for a form -/

/-- **A3.** If `A` is symmetric for a positive definite form and preserves `U`, then any
submodule `N` containing every eigenvector of `A` in `U` contains `U`. -/
theorem le_of_eigen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (P : PosForm V) (A : V →L[ℝ] V)
    (hA : ∀ v w, P.Q (A v) w = P.Q v (A w)) {U N : Submodule ℝ V}
    (hU : ∀ u ∈ U, A u ∈ U) (hN : ∀ u ∈ U, ∀ μ : ℝ, A u = μ • u → u ∈ N) : U ≤ N := by
  let e := QSpace.equiv P
  let f : V →ₗ[ℝ] QSpace P := e.toLinearMap
  have hf : Function.Injective f := e.injective
  let A' : QSpace P →ₗ[ℝ] QSpace P := f ∘ₗ (A : V →ₗ[ℝ] V) ∘ₗ e.symm.toLinearMap
  have hA'e : ∀ v, A' (f v) = f (A v) := fun v => by
    simp only [A', f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_coe]
  have hA' : A'.IsSymmetric := fun x y => by
    change P.Q (A (e.symm x)) (e.symm y) = P.Q (e.symm x) (A (e.symm y))
    exact hA _ _
  let U' : Submodule ℝ (QSpace P) := U.map f
  have hU' : ∀ u ∈ U', A' u ∈ U' := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hA'e]
    exact Submodule.mem_map_of_mem (hU u hu)
  have htop : (⨆ μ, Module.End.eigenspace (A'.restrict hU') μ) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp
      (hA'.restrict_invariant hU').orthogonalComplement_iSup_eigenspaces_eq_bot
  have hle : (⨆ μ, Module.End.eigenspace (A'.restrict hU') μ) ≤
      (N.map f).comap U'.subtype := by
    refine iSup_le fun μ w hw => ?_
    rw [Module.End.mem_eigenspace_iff] at hw
    obtain ⟨v, hv, hve⟩ := Submodule.mem_map.mp w.2
    have h2 : A' (f v) = μ • f v := by
      rw [hve]
      exact congrArg Subtype.val hw
    have h3 : A v = μ • v := by
      apply hf
      rw [map_smul, ← hA'e, h2]
    exact Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨v, hN v hv μ h3, hve⟩)
  intro u hu
  have hw : (⟨f u, Submodule.mem_map_of_mem hu⟩ : U') ∈
      ⨆ μ, Module.End.eigenspace (A'.restrict hU') μ := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨v, hvN, hve⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp (hle hw))
  have hvu : f v = f u := hve
  rw [← hf hvu]
  exact hvN

/-! ### B5: the key lemma -/

variable (X) in
/-- `Z(X)` as a submodule. -/
def skewSubmodule : Submodule ℝ (X →L[ℝ] X) where
  carrier := skewHermitian X
  add_mem' := add_mem_skewHermitian
  zero_mem' := zero_mem_skewHermitian
  smul_mem' := smul_mem_skewHermitian

/-- The subspace `Z x + ℝ x`. -/
def goodSub (x : X) : Submodule ℝ X where
  carrier := {v | ∃ T ∈ skewHermitian X, ∃ c : ℝ, v = T x + c • x}
  add_mem' := by
    rintro _ _ ⟨T1, h1, c1, rfl⟩ ⟨T2, h2, c2, rfl⟩
    exact ⟨T1 + T2, add_mem_skewHermitian h1 h2, c1 + c2, by
      rw [ContinuousLinearMap.add_apply, add_smul]
      abel⟩
  zero_mem' := ⟨0, zero_mem_skewHermitian, 0, by simp⟩
  smul_mem' := by
    rintro r _ ⟨T1, h1, c1, rfl⟩
    exact ⟨r • T1, smul_mem_skewHermitian r h1, r * c1, by
      rw [ContinuousLinearMap.smul_apply, smul_add, smul_smul]⟩

theorem mem_goodSub {x v : X} :
    v ∈ goodSub x ↔ ∃ T ∈ skewHermitian X, ∃ c : ℝ, v = T x + c • x := Iff.rfl

/-- The form `Q₂ ((v, v'), (u, u')) = Q(v, u) + Q(v', u')` on `X × X`. -/
def pairForm (P : PosForm X) : PosForm (X × X) where
  Q := P.Q.bilinearComp (ContinuousLinearMap.fst ℝ X X) (ContinuousLinearMap.fst ℝ X X) +
    P.Q.bilinearComp (ContinuousLinearMap.snd ℝ X X) (ContinuousLinearMap.snd ℝ X X)
  symm p q := by
    show P.Q p.1 q.1 + P.Q p.2 q.2 = P.Q q.1 p.1 + P.Q q.2 p.2
    rw [P.symm p.1, P.symm p.2]
  pos p hp := by
    show 0 < P.Q p.1 p.1 + P.Q p.2 p.2
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
      rw [h1]
      simp only [map_zero, zero_add]
      exact P.pos _ h2
    · exact add_pos_of_pos_of_nonneg (P.pos _ h1) (form_nonneg P _)

theorem pairForm_apply (P : PosForm X) (p q : X × X) :
    (pairForm P).Q p q = P.Q p.1 q.1 + P.Q p.2 q.2 := rfl

/-- The operator `𝒮 (v, v') = (S v - ω v', S v' + ω v)` on `X × X`. -/
def pairRot (S : X →L[ℝ] X) (ω : ℝ) : X × X →L[ℝ] X × X :=
  (S.comp (ContinuousLinearMap.fst ℝ X X) - ω • ContinuousLinearMap.snd ℝ X X).prod
    (S.comp (ContinuousLinearMap.snd ℝ X X) + ω • ContinuousLinearMap.fst ℝ X X)

theorem pairRot_apply (S : X →L[ℝ] X) (ω : ℝ) (p : X × X) :
    pairRot S ω p = (S p.1 - ω • p.2, S p.2 + ω • p.1) := rfl

/-- The map `ι T = (ω T x, T (S x))`. -/
def pairEval (S : X →L[ℝ] X) (ω : ℝ) (x : X) : (X →L[ℝ] X) →ₗ[ℝ] X × X where
  toFun T := (ω • T x, T (S x))
  map_add' T U := by
    simp only [ContinuousLinearMap.add_apply, smul_add, Prod.mk_add_mk]
  map_smul' c T := by
    simp only [ContinuousLinearMap.smul_apply, RingHom.id_apply, Prod.smul_mk, smul_comm ω c]

theorem pairEval_apply (S : X →L[ℝ] X) (ω : ℝ) (x : X) (T : X →L[ℝ] X) :
    pairEval S ω x T = (ω • T x, T (S x)) := rfl

/-- **B5 (key lemma).** In finite dimension suppose every operator in `Z` is skew for the
inner product `Q`, `S ∈ Z`, `ω > 0` and `Q(Sv,Sv) ≤ ω² Q(v,v)` for all `v`. Assume B4 on
`W = ker (S² + ω² I)`, so for each `T ∈ Z` some `c` satisfies `Q(Sv,Tv) = c Q(v,v)` for
all `v ∈ W`. Then `T (S x) ∈ Z x + ℝ x` for every `x ∈ W` and `T ∈ Z`. -/
theorem key_lemma [FiniteDimensional ℝ X] (P : PosForm X)
    (hskew : ∀ S ∈ skewHermitian X, ∀ x y, P.Q (S x) y = -P.Q x (S y))
    {S : X →L[ℝ] X} (hS : S ∈ skewHermitian X) {ω : ℝ} (hω : 0 < ω)
    (hb : ∀ x, P.Q (S x) (S x) ≤ ω ^ 2 * P.Q x x)
    (hFO : ∀ T ∈ skewHermitian X, ∃ c0 : ℝ, ∀ v, S (S v) = -(ω ^ 2) • v →
      P.Q (S v) (T v) = c0 * P.Q v v)
    {x : X} (hx : S (S x) = -(ω ^ 2) • x) {T : X →L[ℝ] X} (hT : T ∈ skewHermitian X) :
    ∃ T'' ∈ skewHermitian X, ∃ c : ℝ, T (S x) = T'' x + c • x := by
  have hSk := hskew S hS
  have hω0 : ω ≠ 0 := hω.ne'
  have hRι : ∀ U : X →L[ℝ] X,
      pairRot S ω (pairEval S ω x U) = pairEval S ω x (S * U - U * S) := by
    intro U
    rw [pairRot_apply, pairEval_apply, pairEval_apply]
    ext
    · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_smul,
        smul_sub]
    · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_smul, hx]
      module
  have hskew2 : ∀ v w : X × X,
      (pairForm P).Q (pairRot S ω v) w = -(pairForm P).Q v (pairRot S ω w) := by
    intro v w
    rw [pairForm_apply, pairForm_apply, pairRot_apply, pairRot_apply]
    simp only [map_sub, map_add, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hSk v.1 w.1, hSk v.2 w.2]
    ring
  have hsym : ∀ v w : X × X,
      (pairForm P).Q (((pairRot S ω).comp (pairRot S ω)) v) w =
        (pairForm P).Q v (((pairRot S ω).comp (pairRot S ω)) w) := by
    intro v w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hskew2, hskew2, neg_neg]
  have hM : ∀ u ∈ (skewSubmodule X).map (pairEval S ω x),
      ((pairRot S ω).comp (pairRot S ω)) u ∈ (skewSubmodule X).map (pairEval S ω x) := by
    rintro _ ⟨U, hU, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hRι, hRι]
    exact Submodule.mem_map_of_mem (lie_mem_skewHermitian hS (lie_mem_skewHermitian hS hU))
  have heig : ∀ u ∈ (skewSubmodule X).map (pairEval S ω x), ∀ μ : ℝ,
      ((pairRot S ω).comp (pairRot S ω)) u = μ • u →
        u ∈ (goodSub x).comap (LinearMap.snd ℝ X X) := by
    rintro _ ⟨T', hT', rfl⟩ μ hμ
    have hT'Z : T' ∈ skewHermitian X := hT'
    show T' (S x) ∈ goodSub x
    rw [mem_goodSub]
    obtain ⟨U, hUdef⟩ : ∃ U, U = S * T' - T' * S := ⟨_, rfl⟩
    have hUZ : U ∈ skewHermitian X := by
      rw [hUdef]
      exact lie_mem_skewHermitian hS hT'Z
    rw [ContinuousLinearMap.comp_apply, hRι T', ← hUdef, hRι U] at hμ
    have hQ : μ * (pairForm P).Q (pairEval S ω x T') (pairEval S ω x T') =
        -(pairForm P).Q (pairEval S ω x U) (pairEval S ω x U) := by
      have h := hskew2 (pairRot S ω (pairEval S ω x T')) (pairEval S ω x T')
      rw [hRι T', ← hUdef, hRι U, hμ, map_smul, ContinuousLinearMap.smul_apply,
        smul_eq_mul] at h
      exact h
    have hr : U x = S (T' x) - T' (S x) := by
      simp only [hUdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply]
    have hs : U (S x) = S (T' (S x)) + ω ^ 2 • T' x := by
      simp only [hUdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hx,
        map_smul, map_neg, neg_smul, sub_neg_eq_add]
    rcases lt_trichotomy μ 0 with hneg | hzero | hpos
    · -- `μ = -ν² < 0`: the frequency `ω + ν` vector vanishes.
      obtain ⟨ν, hν, hν2⟩ : ∃ ν : ℝ, 0 < ν ∧ ν ^ 2 = -μ :=
        ⟨Real.sqrt (-μ), Real.sqrt_pos.mpr (by linarith), Real.sq_sqrt (by linarith)⟩
      have hμ' : μ = -(ν ^ 2) := by linarith
      have h1 : S (U x) - U (S x) = μ • T' x := by
        have e := congrArg Prod.fst hμ
        simp only [pairEval_apply, Prod.smul_fst, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.mul_apply] at e
        rw [smul_comm μ ω] at e
        exact smul_right_injective X hω0 e
      have h2 : S (U (S x)) + ω ^ 2 • U x = μ • T' (S x) := by
        have e := congrArg Prod.snd hμ
        simp only [pairEval_apply, Prod.smul_snd, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.mul_apply, hx, map_smul, map_neg, neg_smul, sub_neg_eq_add] at e
        exact e
      have hSp : S (T' x) = U x + T' (S x) := by
        rw [hr]
        abel
      have hSq : S (T' (S x)) = U (S x) - ω ^ 2 • T' x := by
        rw [hs]
        abel
      have hSr : S (U x) = U (S x) + μ • T' x := by
        rw [← h1]
        abel
      have hSs : S (U (S x)) = μ • T' (S x) - ω ^ 2 • U x := by
        rw [← h2]
        abel
      have hSa : S ((ω * ν) • T' x - U (S x)) = (ω + ν) • (ω • U x + ν • T' (S x)) := by
        simp only [map_sub, map_smul, hSp, hSs, hμ']
        module
      have hSb : S (ω • U x + ν • T' (S x)) = -(ω + ν) • ((ω * ν) • T' x - U (S x)) := by
        simp only [map_add, map_smul, hSr, hSq, hμ']
        module
      have hA := hb ((ω * ν) • T' x - U (S x))
      have hB := hb (ω • U x + ν • T' (S x))
      rw [hSa, form_smul] at hA
      rw [hSb, form_smul] at hB
      have hb0 := eq_zero_of_form_le P
        (squeeze hω hν (form_nonneg P _) hA hB)
      refine ⟨(-(ω * ν⁻¹)) • U, smul_mem_skewHermitian _ hUZ, 0, ?_⟩
      rw [zero_smul, add_zero, ContinuousLinearMap.smul_apply]
      apply smul_right_injective X hν.ne'
      show ν • T' (S x) = ν • ((-(ω * ν⁻¹)) • U x)
      have hcoef : ν * -(ω * ν⁻¹) = -ω := by
        rw [mul_neg, mul_comm ω, ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]
      rw [smul_smul, hcoef, neg_smul]
      exact eq_neg_of_add_eq_zero_right hb0
    · -- `μ = 0`: `T' (S x) ∈ ℝ x` by first-order optimality.
      have h0 : (pairForm P).Q (pairEval S ω x U) (pairEval S ω x U) ≤ 0 := by
        rw [hzero, zero_mul] at hQ
        linarith
      have hz := eq_zero_of_form_le (pairForm P) h0
      have hUx : U x = 0 := by
        have e := congrArg Prod.fst hz
        simp only [pairEval_apply, Prod.fst_zero] at e
        exact (smul_eq_zero.mp e).resolve_left hω0
      have hUSx : U (S x) = 0 := by
        have e := congrArg Prod.snd hz
        simpa only [pairEval_apply, Prod.snd_zero] using e
      have hp : S (T' x) = T' (S x) := by
        rw [hr] at hUx
        exact sub_eq_zero.mp hUx
      have hq : S (T' (S x)) = -(ω ^ 2) • T' x := by
        rw [hs] at hUSx
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hUSx
      have hqW : S (S (T' (S x))) = -(ω ^ 2) • T' (S x) := by
        rw [hq, map_smul, hp]
      obtain ⟨c0, hc0⟩ := hFO T' hT'Z
      obtain ⟨u, hu⟩ : ∃ u, u = T' (S x) + c0 • x := ⟨_, rfl⟩
      have huW : S (S u) = -(ω ^ 2) • u := by
        rw [hu]
        simp only [map_add, map_smul, hqW, hx]
        module
      have h3 := polar P hc0 hx huW
      have e1 : P.Q (S x) (T' u) = -P.Q (T' (S x)) u := by
        rw [hskew T' hT'Z (S x) u, neg_neg]
      have e2 : P.Q (S u) (T' x) = -P.Q (T' (S x)) u := by
        rw [hSk u (T' x), hp, P.symm u]
      have e3 : P.Q (T' (S x) + c0 • x) u = P.Q (T' (S x)) u + c0 * P.Q x u := by
        rw [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul]
      rw [← hu] at e3
      have hqu : P.Q u u = 0 := by
        rw [e3]
        linarith
      have hu0 := eq_zero_of_form_le P hqu.le
      rw [hu] at hu0
      refine ⟨0, zero_mem_skewHermitian, -c0, ?_⟩
      rw [ContinuousLinearMap.zero_apply, zero_add, neg_smul]
      exact eq_neg_of_add_eq_zero_left hu0
    · -- `μ > 0`: then `ι T' = 0`.
      have h0 : (pairForm P).Q (pairEval S ω x T') (pairEval S ω x T') ≤ 0 := by
        have := form_nonneg (pairForm P) (pairEval S ω x U)
        by_contra hc
        push_neg at hc
        have := mul_pos hpos hc
        linarith
      have hz := eq_zero_of_form_le (pairForm P) h0
      have hq : T' (S x) = 0 := by
        have e := congrArg Prod.snd hz
        simpa only [pairEval_apply, Prod.snd_zero] using e
      refine ⟨0, zero_mem_skewHermitian, 0, ?_⟩
      rw [hq, ContinuousLinearMap.zero_apply, zero_smul, add_zero]
  have hfin := le_of_eigen (pairForm P) ((pairRot S ω).comp (pairRot S ω)) hsym hM heig
    (Submodule.mem_map_of_mem (show T ∈ skewSubmodule X from hT))
  exact mem_goodSub.mp (Submodule.mem_comap.mp hfin)

end Key

/-- **B2(b), B2(c) and B5.** For an `Iso(X)`-invariant inner product `Q` (for which every
`S ∈ Z(X)` is skew) and `Z(X) ≠ 0`, there are `S ∈ Z(X)` and `ω > 0` with `|S x| ≤ ω |x|`, a
nonzero `x` with `S² x = -ω² x`, and `S' (S x) ∈ Z x + ℝ x` for every such `x` and `S' ∈ Z(X)`.
-/
theorem exists_top_frequency [FiniteDimensional ℝ X] (P : PosForm X)
    (hskew : ∀ S ∈ skewHermitian X, ∀ x y, P.Q (S x) y = -P.Q x (S y))
    (hZ : ∃ S ∈ skewHermitian X, S ≠ 0) :
    ∃ S ∈ skewHermitian X, ∃ ω : ℝ, 0 < ω ∧
      (∀ x, P.Q (S x) (S x) ≤ ω ^ 2 * P.Q x x) ∧
      (∃ x, x ≠ 0 ∧ S (S x) = -(ω ^ 2) • x) ∧
      ∀ x, S (S x) = -(ω ^ 2) • x → ∀ S' ∈ skewHermitian X,
        ∃ S'' ∈ skewHermitian X, ∃ c : ℝ, S' (S x) = S'' x + c • x := by
  obtain ⟨S, hS, m, hm, hsS, hbound, x0, hx0, heq⟩ := Key.exists_optimal P hZ
  have hpos : 0 < m * Key.hsForm P S S := mul_pos hm hsS
  obtain ⟨ω, hω, hω2⟩ : ∃ ω : ℝ, 0 < ω ∧ ω ^ 2 = m * Key.hsForm P S S :=
    ⟨Real.sqrt _, Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩
  have hb : ∀ x, P.Q (S x) (S x) ≤ ω ^ 2 * P.Q x x := fun x => by
    rw [hω2]
    exact hbound S hS x
  have heq' : P.Q (S x0) (S x0) = ω ^ 2 * P.Q x0 x0 := by
    rw [hω2]
    exact heq
  have hFO : ∀ T ∈ skewHermitian X, ∃ c0 : ℝ, ∀ v, S (S v) = -(ω ^ 2) • v →
      P.Q (S v) (T v) = c0 * P.Q v v := fun T hT =>
    ⟨m * Key.hsForm P S T, fun v hv => Key.first_order P hS (hskew S hS) hbound hω2 hT hv⟩
  exact ⟨S, hS, ω, hω, hb, ⟨x0, hx0, Key.eigen_of_eq P (hskew S hS) hb heq'⟩,
    fun x hx T hT => Key.key_lemma P hskew hS hω hb hFO hx hT⟩

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
