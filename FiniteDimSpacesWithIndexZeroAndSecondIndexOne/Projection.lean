/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.QSpace
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Rotation
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Top-frequency orthogonal projection and contractive perturbations. The maps `P` and
`P ± ε S (1 - P)` are contractive.

Let `X` be a finite-dimensional real normed space, `Q` an inner product on `X` and `ω > 0`.
Suppose `S ∈ Z(X)` is skew for `Q` and `Q(Sx, Sx) ≤ ω² Q(x, x)` for all `x`. Then
`-S²` is symmetric for `Q` (spectral theorem in `QSpace`), so `X` is spanned by vectors `v` with
`S² v = -m² v`, `0 ≤ m ≤ ω`. Let `Pr` keep the components with `m = ω`. The isometries
`V_j = (-1)^j e^{(jπ/ω) S}` act by `V_j v = cos (jπ) v` at `m = 0` and, for `m > 0`, by
`V_j v = cos (j θ_m) v + (sin (j θ_m) / m) S v`
with `θ_m = π (1 + m/ω)`, and `θ_m ∈ 2πℤ` only for `m = ω`. With `ψ_j = Σ_{μ ∈ Λ} 2μ sin (j θ_μ)`
over the frequencies `Λ` in `(0, ω)`, Cesàro means of `cos (j φ)` and `sin (j φ)` (geometric sums)
give `(1/N) Σ_{j<N} (1 + s ψ_j) V_j z → Pr z + s S (z - Pr z)`. For `|s| ≤ ε` the weights are
`≥ 0` with mean `1`, so the limit has norm at most `‖z‖`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

open Filter Topology
open scoped Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Projection

/-! ### Cesàro means -/

/-- `f` has Cesàro mean `a`: `(1/N) Σ_{j<N} f j → a`. -/
def HasMean (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f j) atTop (𝓝 a)

theorem HasMean.congr {f g : ℕ → ℝ} {a b : ℝ} (h : HasMean f a) (hfg : ∀ j, f j = g j)
    (hab : a = b) : HasMean g b := by
  have e : f = g := funext hfg
  subst e hab
  exact h

theorem HasMean.add {f g : ℕ → ℝ} {a b : ℝ} (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun j => f j + g j) (a + b) := by
  unfold HasMean at *
  simp only [Finset.sum_add_distrib, mul_add]
  exact hf.add hg

theorem HasMean.const_mul {f : ℕ → ℝ} {a : ℝ} (hf : HasMean f a) (c : ℝ) :
    HasMean (fun j => c * f j) (c * a) := by
  unfold HasMean at *
  refine Tendsto.congr (fun N => ?_) (hf.const_mul c)
  rw [← Finset.mul_sum]
  ring

theorem HasMean.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (a i)) :
    HasMean (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, a i) := by
  unfold HasMean at *
  refine Tendsto.congr (fun N => ?_) (tendsto_finset_sum s h)
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem hasMean_const (c : ℝ) : HasMean (fun _ => c) c := by
  unfold HasMean
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]

/-- A sequence with bounded partial sums has Cesàro mean `0`. -/
theorem hasMean_zero_of_bdd {f : ℕ → ℝ} {C : ℝ} (h : ∀ N, |∑ j ∈ Finset.range N, f j| ≤ C) :
    HasMean f 0 := by
  unfold HasMean
  refine squeeze_zero_norm (a := fun N : ℕ => C / N) (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (h N) (Nat.cast_nonneg N)

theorem norm_geom_sum_le {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq h1, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

theorem cexp_pow (φ : ℝ) (j : ℕ) :
    Complex.exp (φ * Complex.I) ^ j = Complex.exp (((j * φ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem hasMean_sin (φ : ℝ) : HasMean (fun j : ℕ => Real.sin (j * φ)) 0 := by
  have him : ∀ j : ℕ, Real.sin (j * φ) = (Complex.exp (φ * Complex.I) ^ j).im := fun j => by
    rw [cexp_pow, Complex.exp_ofReal_mul_I_im]
  by_cases h1 : Complex.exp (φ * Complex.I) = 1
  · refine hasMean_zero_of_bdd (C := 0) fun N => ?_
    simp only [him, h1, one_pow, Complex.one_im, Finset.sum_const_zero, abs_zero, le_refl]
  · refine hasMean_zero_of_bdd (C := 2 / ‖Complex.exp (φ * Complex.I) - 1‖) fun N => ?_
    simp only [him, ← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans
      (norm_geom_sum_le (Complex.norm_exp_ofReal_mul_I φ) h1 N)

theorem hasMean_cos {φ : ℝ} (h : Real.cos φ ≠ 1) :
    HasMean (fun j : ℕ => Real.cos (j * φ)) 0 := by
  have hre : ∀ j : ℕ, Real.cos (j * φ) = (Complex.exp (φ * Complex.I) ^ j).re := fun j => by
    rw [cexp_pow, Complex.exp_ofReal_mul_I_re]
  have h1 : Complex.exp (φ * Complex.I) ≠ 1 := fun e => h (by
    rw [← Complex.exp_ofReal_mul_I_re, e, Complex.one_re])
  refine hasMean_zero_of_bdd (C := 2 / ‖Complex.exp (φ * Complex.I) - 1‖) fun N => ?_
  simp only [hre, ← Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans
    (norm_geom_sum_le (Complex.norm_exp_ofReal_mul_I φ) h1 N)

theorem hasMean_sin_mul_cos (α β : ℝ) :
    HasMean (fun j : ℕ => Real.sin (j * α) * Real.cos (j * β)) 0 :=
  (((hasMean_sin (α + β)).add (hasMean_sin (α - β))).const_mul (1 / 2)).congr
    (fun j => by simp only [mul_add, mul_sub, Real.sin_add, Real.sin_sub]; ring) (by norm_num)

theorem hasMean_sin_mul_sin {α β a : ℝ} (h : Real.cos (α + β) ≠ 1)
    (ha : HasMean (fun j : ℕ => Real.cos (j * (α - β))) a) :
    HasMean (fun j : ℕ => Real.sin (j * α) * Real.sin (j * β)) (a / 2) :=
  ((ha.add ((hasMean_cos h).const_mul (-1))).const_mul (1 / 2)).congr
    (fun j => by simp only [mul_add, mul_sub, Real.cos_add, Real.cos_sub]; ring) (by ring)

/-! ### The angles `θ_m = π (1 + m/ω)` -/

/-- The angle `θ_m = π (1 + m / ω)` by which `U = -e^{(π/ω) S}` turns a vector of frequency
`m`. -/
noncomputable def turnAngle (ω m : ℝ) : ℝ := π * (1 + m / ω)

theorem cos_ne_one_of {x : ℝ} (h1 : -(2 * π) < x) (h2 : x < 2 * π) (h0 : x ≠ 0) :
    Real.cos x ≠ 1 := fun h => h0 ((Real.cos_eq_one_iff_of_lt_of_lt h1 h2).mp h)

theorem cos_turnAngle_ne_one {ω m : ℝ} (hω : 0 < ω) (hm0 : 0 ≤ m) (hmω : m < ω) :
    Real.cos (turnAngle ω m) ≠ 1 := by
  have h1 : 0 ≤ m / ω := div_nonneg hm0 hω.le
  have h2 : m / ω < 1 := (div_lt_one hω).mpr hmω
  have hπ := Real.pi_pos
  unfold turnAngle
  refine cos_ne_one_of ?_ ?_ ?_
  · nlinarith [mul_pos hπ (show (0 : ℝ) < 1 + m / ω by linarith)]
  · nlinarith [mul_pos hπ (show (0 : ℝ) < 1 - m / ω by linarith)]
  · exact (mul_pos hπ (by linarith)).ne'

theorem cos_mul_turnAngle_self {ω : ℝ} (hω : 0 < ω) (j : ℕ) :
    Real.cos (j * turnAngle ω ω) = 1 := by
  have e : (j : ℝ) * turnAngle ω ω = j * (2 * π) := by
    rw [turnAngle, div_self hω.ne']
    ring
  rw [e, Real.cos_nat_mul_two_pi]

theorem cos_turnAngle_add_ne_one {ω μ m : ℝ} (hω : 0 < ω) (hμ0 : 0 < μ) (hμω : μ < ω)
    (hm0 : 0 ≤ m) (hmω : m ≤ ω) : Real.cos (turnAngle ω μ + turnAngle ω m) ≠ 1 := by
  have h1 : 0 < μ / ω := div_pos hμ0 hω
  have h2 : μ / ω < 1 := (div_lt_one hω).mpr hμω
  have h3 : 0 ≤ m / ω := div_nonneg hm0 hω.le
  have h4 : m / ω ≤ 1 := (div_le_one hω).mpr hmω
  have hπ := Real.pi_pos
  have e : turnAngle ω μ + turnAngle ω m = π * (μ / ω + m / ω) + 2 * π := by
    unfold turnAngle
    ring
  rw [e, Real.cos_add_two_pi]
  refine cos_ne_one_of ?_ ?_ ?_
  · nlinarith [mul_pos hπ (show (0 : ℝ) < μ / ω + m / ω by linarith)]
  · nlinarith [mul_pos hπ (show (0 : ℝ) < 2 - (μ / ω + m / ω) by linarith)]
  · exact (mul_pos hπ (by linarith)).ne'

theorem cos_turnAngle_sub_ne_one {ω μ m : ℝ} (hω : 0 < ω) (hμ0 : 0 < μ) (hμω : μ < ω)
    (hm0 : 0 ≤ m) (hmω : m ≤ ω) (hne : μ ≠ m) :
    Real.cos (turnAngle ω μ - turnAngle ω m) ≠ 1 := by
  have h1 : 0 < μ / ω := div_pos hμ0 hω
  have h2 : μ / ω < 1 := (div_lt_one hω).mpr hμω
  have h3 : 0 ≤ m / ω := div_nonneg hm0 hω.le
  have h4 : m / ω ≤ 1 := (div_le_one hω).mpr hmω
  have hπ := Real.pi_pos
  have e : turnAngle ω μ - turnAngle ω m = π * (μ / ω - m / ω) := by
    unfold turnAngle
    ring
  rw [e]
  refine cos_ne_one_of ?_ ?_ ?_
  · nlinarith [mul_pos hπ (show (0 : ℝ) < μ / ω - m / ω + 2 by linarith)]
  · nlinarith [mul_pos hπ (show (0 : ℝ) < 2 - (μ / ω - m / ω) by linarith)]
  · refine mul_ne_zero hπ.ne' (sub_ne_zero.mpr fun h => hne ?_)
    exact (div_left_inj' hω.ne').mp h

/-! ### The weights `ψ_j` and their means against `cos (j θ_m)`, `sin (j θ_m)` -/

/-- `ψ_j = Σ_{μ ∈ Λ} 2 μ sin (j θ_μ)`. -/
noncomputable def weight (ω : ℝ) (Λ : Finset ℝ) (j : ℕ) : ℝ :=
  ∑ μ ∈ Λ, 2 * μ * Real.sin (j * turnAngle ω μ)

theorem hasMean_weight (ω : ℝ) (Λ : Finset ℝ) : HasMean (weight ω Λ) 0 :=
  (HasMean.sum Λ fun μ _ => (hasMean_sin (turnAngle ω μ)).const_mul (2 * μ)).congr
    (fun j => rfl) (by simp)

theorem abs_weight_le (ω : ℝ) {Λ : Finset ℝ} (hΛ : ∀ μ ∈ Λ, 0 ≤ μ) (j : ℕ) :
    |weight ω Λ j| ≤ ∑ μ ∈ Λ, 2 * μ := by
  unfold weight
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
  have h2 : (0 : ℝ) ≤ 2 * μ := by linarith [hΛ μ hμ]
  rw [abs_mul, abs_of_nonneg h2]
  exact mul_le_of_le_one_right h2 (Real.abs_sin_le_one _)

theorem hasMean_cos_turnAngle {ω m : ℝ} (hω : 0 < ω) (hm0 : 0 ≤ m) (hmω : m ≤ ω) :
    HasMean (fun j : ℕ => Real.cos (j * turnAngle ω m)) (if m = ω then 1 else 0) := by
  by_cases h : m = ω
  · rw [if_pos h]
    subst h
    exact (hasMean_const 1).congr (fun j => (cos_mul_turnAngle_self hω j).symm) rfl
  · rw [if_neg h]
    exact hasMean_cos (cos_turnAngle_ne_one hω hm0 (lt_of_le_of_ne hmω h))

theorem hasMean_weight_mul_cos (ω : ℝ) (Λ : Finset ℝ) (β : ℝ) :
    HasMean (fun j : ℕ => weight ω Λ j * Real.cos (j * β)) 0 :=
  (HasMean.sum Λ fun μ _ => (hasMean_sin_mul_cos (turnAngle ω μ) β).const_mul (2 * μ)).congr
    (fun j => by
      rw [weight, Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ => by ring)
    (by simp)

theorem hasMean_sin_mul_sin_turnAngle {ω μ m : ℝ} (hω : 0 < ω) (hμ0 : 0 < μ) (hμω : μ < ω)
    (hm0 : 0 ≤ m) (hmω : m ≤ ω) :
    HasMean (fun j : ℕ => Real.sin (j * turnAngle ω μ) * Real.sin (j * turnAngle ω m))
      ((if μ = m then 1 else 0) / 2) := by
  refine hasMean_sin_mul_sin (a := if μ = m then 1 else 0)
    (cos_turnAngle_add_ne_one hω hμ0 hμω hm0 hmω) ?_
  by_cases h : μ = m
  · rw [if_pos h, h, sub_self]
    exact (hasMean_const 1).congr (fun j => by rw [mul_zero, Real.cos_zero]) rfl
  · rw [if_neg h]
    exact hasMean_cos (cos_turnAngle_sub_ne_one hω hμ0 hμω hm0 hmω h)

theorem hasMean_weight_mul_sin {ω : ℝ} (hω : 0 < ω) {Λ : Finset ℝ}
    (hΛ : ∀ μ ∈ Λ, 0 < μ ∧ μ < ω) {m : ℝ} (hm0 : 0 ≤ m) (hmω : m ≤ ω) :
    HasMean (fun j : ℕ => weight ω Λ j * Real.sin (j * turnAngle ω m))
      (if m ∈ Λ then m else 0) := by
  refine (HasMean.sum Λ fun μ hμ => (hasMean_sin_mul_sin_turnAngle hω (hΛ μ hμ).1 (hΛ μ hμ).2
    hm0 hmω).const_mul (2 * μ)).congr
    (fun j => by
      rw [weight, Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ => by ring) ?_
  have e : ∀ μ : ℝ, 2 * μ * ((if μ = m then 1 else 0) / 2) = if μ = m then μ else 0 :=
    fun μ => by split_ifs <;> ring
  simp only [e, Finset.sum_ite_eq']

/-! ### The isometries `V_j` and the weighted means -/

/-- `V_j = (-1)^j e^{(jπ/ω) S}`, the `j`-th power of `U = -e^{(π/ω) S}`. -/
noncomputable def turn (S : X →L[ℝ] X) (ω : ℝ) (j : ℕ) : X →L[ℝ] X :=
  ((-1 : ℝ) ^ j) • NormedSpace.exp (((j : ℝ) * (π / ω)) • S)

theorem turn_mem_isometries [FiniteDimensional ℝ X] {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) (ω : ℝ) (j : ℕ) : turn S ω j ∈ isometries X := fun x => by
  have h := exp_mem_isometries (smul_mem_skewHermitian ((j : ℝ) * (π / ω)) hS) x
  rw [turn, ContinuousLinearMap.smul_apply, norm_smul, h, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]

/-- **C1 on a frequency.** If `S² v = -m² v` (and `S v = 0` when `m = 0`), then
`V_j v = cos (jπ) v` when `m = 0`, and for `m ≠ 0`
`V_j v = cos (j θ_m) v + (sin (j θ_m) / m) S v`. -/
theorem turn_apply_of_freq [FiniteDimensional ℝ X] {S : X →L[ℝ] X} {ω : ℝ} {v : X} {m : ℝ}
    (hv : S (S v) = -(m ^ 2) • v) (h0 : m = 0 → S v = 0) (j : ℕ) :
    turn S ω j v =
      Real.cos (j * turnAngle ω m) • v + (Real.sin (j * turnAngle ω m) / m) • S v := by
  have e : (j : ℝ) * turnAngle ω m = (j : ℝ) * (π / ω) * m + j * π := by
    unfold turnAngle
    ring
  rw [turn, ContinuousLinearMap.smul_apply, e, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    rw [exp_smul_apply_of_eq_zero (h0 rfl), h0 rfl]
    simp
  · rw [exp_smul_apply_of_sq hm hv, smul_add, smul_smul, smul_smul, mul_div_assoc]

/-- The weighted mean `(1/N) Σ_{j<N} (1 + s ψ_j) V_j`. -/
noncomputable def avg (S : X →L[ℝ] X) (ω : ℝ) (Λ : Finset ℝ) (s : ℝ) (N : ℕ) : X →L[ℝ] X :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, (1 + s * weight ω Λ j) • turn S ω j

theorem avg_apply (S : X →L[ℝ] X) (ω : ℝ) (Λ : Finset ℝ) (s : ℝ) (N : ℕ) (z : X) :
    avg S ω Λ s N z =
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, (1 + s * weight ω Λ j) • turn S ω j z := by
  simp only [avg, ContinuousLinearMap.smul_apply, sum_apply]

theorem tendsto_mean_smul_add {a b : ℕ → ℝ} {A B : ℝ} (ha : HasMean a A) (hb : HasMean b B)
    (v w : X) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, (a j • v + b j • w)) atTop
      (𝓝 (A • v + B • w)) := by
  unfold HasMean at ha hb
  refine Tendsto.congr (fun N => ?_) ((ha.smul_const v).add (hb.smul_const w))
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, smul_add, smul_smul,
    smul_smul]

/-- The weighted means on one vector of frequency `m`: the limit is `v` if `m = ω` and
`s S v` otherwise. -/
theorem tendsto_avg_apply [FiniteDimensional ℝ X] {S : X →L[ℝ] X} {ω : ℝ} (hω : 0 < ω)
    {Λ : Finset ℝ} (hΛ : ∀ μ ∈ Λ, 0 < μ ∧ μ < ω) (s : ℝ) {v : X} {m : ℝ}
    (hv : S (S v) = -(m ^ 2) • v) (h0 : m = 0 → S v = 0) (hm0 : 0 ≤ m) (hmω : m ≤ ω)
    (hmΛ : 0 < m → m < ω → m ∈ Λ) :
    Tendsto (fun N => avg S ω Λ s N v) atTop
      (𝓝 ((if m = ω then v else 0) + s • (if m = ω then 0 else S v))) := by
  have hc : HasMean (fun j : ℕ => (1 + s * weight ω Λ j) * Real.cos (j * turnAngle ω m))
      (if m = ω then 1 else 0) :=
    ((hasMean_cos_turnAngle hω hm0 hmω).add
      ((hasMean_weight_mul_cos ω Λ _).const_mul s)).congr (fun j => by ring) (by ring)
  have hs : HasMean
      (fun j : ℕ => (1 + s * weight ω Λ j) * (Real.sin (j * turnAngle ω m) / m))
      (s * (if m ∈ Λ then m else 0) / m) :=
    (((hasMean_sin _).add ((hasMean_weight_mul_sin hω hΛ hm0 hmω).const_mul s)).const_mul
      m⁻¹).congr (fun j => by ring) (by ring)
  have e : (fun N => avg S ω Λ s N v) = fun N : ℕ => (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N,
      (((1 + s * weight ω Λ j) * Real.cos (j * turnAngle ω m)) • v +
        ((1 + s * weight ω Λ j) * (Real.sin (j * turnAngle ω m) / m)) • S v) := by
    funext N
    rw [avg_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [turn_apply_of_freq hv h0, smul_add, smul_smul, smul_smul]
  rw [e]
  convert tendsto_mean_smul_add hc hs v (S v) using 2
  by_cases hmω' : m = ω
  · have hωΛ : ω ∉ Λ := fun h => lt_irrefl ω (hΛ ω h).2
    simp [hmω', hωΛ]
  · rcases hm0.lt_or_eq with hpos | hzero
    · have hm' : m ∈ Λ := hmΛ hpos (lt_of_le_of_ne hmω hmω')
      simp [hmω', hm', hpos.ne']
    · subst hzero
      simp [h0 rfl, hmω']

/-! ### The spectral decomposition -/

theorem form_self_nonneg (P : PosForm X) (x : X) : 0 ≤ P.Q x x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (P.pos x h).le

theorem eq_zero_of_sq_eq_zero (P : PosForm X) {S : X →L[ℝ] X}
    (hSQ : ∀ x y, P.Q (S x) y = -P.Q x (S y)) {v : X} (hv : S (S v) = 0) : S v = 0 := by
  by_contra h
  have h' := P.pos _ h
  rw [hSQ, hv, map_zero, neg_zero] at h'
  exact lt_irrefl _ h'

/-- Eigenvectors of `S²` for distinct eigenvalues are `Q`-orthogonal. -/
theorem form_eq_zero_of_sq (P : PosForm X) {S : X →L[ℝ] X}
    (hSQ : ∀ x y, P.Q (S x) y = -P.Q x (S y)) {v w : X} {a b : ℝ} (hv : S (S v) = a • v)
    (hw : S (S w) = b • w) (hab : a ≠ b) : P.Q v w = 0 := by
  have e : P.Q (S (S v)) w = P.Q v (S (S w)) := by rw [hSQ, hSQ, neg_neg]
  rw [hv, hw] at e
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at e
  have e2 : (a - b) * P.Q v w = 0 := by linear_combination e
  exact (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr hab)

/-- A `Q`-unit eigenvector of `S²` has eigenvalue `-m²` with `0 ≤ m ≤ ω`. -/
theorem exists_freq (P : PosForm X) {S : X →L[ℝ] X} (hSQ : ∀ x y, P.Q (S x) y = -P.Q x (S y))
    {ω : ℝ} (hω : 0 ≤ ω) (hb : ∀ x, P.Q (S x) (S x) ≤ ω ^ 2 * P.Q x x) {v : X}
    (hv1 : P.Q v v = 1) {l : ℝ} (hl : S (S v) = l • v) :
    ∃ m : ℝ, (0 ≤ m ∧ m ≤ ω) ∧ S (S v) = -(m ^ 2) • v := by
  have hq := form_self_nonneg P (S v)
  have hl' : l = -P.Q (S v) (S v) := by
    have e := hSQ (S v) v
    rw [hl, map_smul, ContinuousLinearMap.smul_apply, hv1, smul_eq_mul, mul_one] at e
    exact e
  refine ⟨Real.sqrt (P.Q (S v) (S v)), ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · calc Real.sqrt (P.Q (S v) (S v)) ≤ Real.sqrt (ω ^ 2) :=
          Real.sqrt_le_sqrt (by simpa [hv1] using hb v)
      _ = ω := Real.sqrt_sq hω
  · rw [hl, Real.sq_sqrt hq, hl']

/-- **A3.** `X` is spanned by eigenvectors of `S²` with eigenvalues `-m²`, `0 ≤ m ≤ ω`:
`z = Σ_i c_i(z) v_i` with `c_i` linear. -/
theorem exists_eigen_decomp [FiniteDimensional ℝ X] (P : PosForm X) {S : X →L[ℝ] X}
    (hSQ : ∀ x y, P.Q (S x) y = -P.Q x (S y)) {ω : ℝ} (hω : 0 ≤ ω)
    (hb : ∀ x, P.Q (S x) (S x) ≤ ω ^ 2 * P.Q x x) :
    ∃ (n : ℕ) (c : Fin n → X →ₗ[ℝ] ℝ) (v : Fin n → X) (m : Fin n → ℝ),
      (∀ i, 0 ≤ m i ∧ m i ≤ ω) ∧ (∀ i, S (S (v i)) = -(m i ^ 2) • v i) ∧
      ∀ z, ∑ i, c i z • v i = z := by
  have hA : (QSpace.lin P (S * S)).IsSymmetric := fun x y => by
    change P.Q (S (S ((QSpace.equiv P).symm x))) ((QSpace.equiv P).symm y) =
      P.Q ((QSpace.equiv P).symm x) (S (S ((QSpace.equiv P).symm y)))
    rw [hSQ, hSQ, neg_neg]
  let b := hA.eigenvectorBasis rfl
  have hev : ∀ i, S (S ((QSpace.equiv P).symm (b i))) =
      hA.eigenvalues rfl i • (QSpace.equiv P).symm (b i) := fun i => by
    have h := hA.apply_eigenvectorBasis rfl i
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    exact congrArg (QSpace.equiv P).symm h
  have hv1 : ∀ i, P.Q ((QSpace.equiv P).symm (b i)) ((QSpace.equiv P).symm (b i)) = 1 :=
    fun i => by
      change inner ℝ (b i) (b i) = 1
      rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  choose m hm hvm using fun i => exists_freq P hSQ hω hb (hv1 i) (hev i)
  refine ⟨_, fun i => innerₛₗ ℝ (b i) ∘ₗ (QSpace.equiv P).toLinearMap,
    fun i => (QSpace.equiv P).symm (b i), m, hm, hvm, fun z => ?_⟩
  change ∑ i, inner ℝ (b i) (QSpace.equiv P z) • (QSpace.equiv P).symm (b i) = z
  calc ∑ i, inner ℝ (b i) (QSpace.equiv P z) • (QSpace.equiv P).symm (b i)
      = (QSpace.equiv P).symm (∑ i, inner ℝ (b i) (QSpace.equiv P z) • b i) := by
        rw [map_sum]
        simp only [map_smul]
    _ = z := by rw [b.sum_repr', LinearEquiv.symm_apply_apply]

/-! ### The projection and the norm bound -/

/-- `z ↦ Σ_i [p i] c_i(z) v_i`. -/
noncomputable def partSum {ι : Type*} [Fintype ι] (c : ι → X →ₗ[ℝ] ℝ) (v : ι → X)
    (p : ι → Prop) [DecidablePred p] : X →ₗ[ℝ] X where
  toFun z := ∑ i, (if p i then c i z else 0) • v i
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [add_smul]
  map_smul' r x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [smul_smul]

theorem partSum_apply {ι : Type*} [Fintype ι] (c : ι → X →ₗ[ℝ] ℝ) (v : ι → X)
    (p : ι → Prop) [DecidablePred p] (z : X) :
    partSum c v p z = ∑ i, (if p i then c i z else 0) • v i := rfl

theorem sub_partSum {ι : Type*} [Fintype ι] {c : ι → X →ₗ[ℝ] ℝ} {v : ι → X}
    (hsum : ∀ z, ∑ i, c i z • v i = z) (p : ι → Prop) [DecidablePred p] (z : X) :
    z - partSum c v p z = ∑ i, (if p i then 0 else c i z) • v i := by
  calc z - partSum c v p z = (∑ i, c i z • v i) - partSum c v p z := by rw [hsum z]
    _ = _ := by
      rw [partSum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp

/-- **C2, the averaging step.** If the weights `1 + s ψ_j` are nonnegative, then
`‖Pr z + s S (z - Pr z)‖ ≤ ‖z‖`. -/
theorem norm_partSum_add_le [FiniteDimensional ℝ X] {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) {ω : ℝ} (hω : 0 < ω) {n : ℕ} {c : Fin n → X →ₗ[ℝ] ℝ}
    {v : Fin n → X} {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i ∧ m i ≤ ω)
    (hv : ∀ i, S (S (v i)) = -(m i ^ 2) • v i) (h0 : ∀ i, m i = 0 → S (v i) = 0)
    (hsum : ∀ z, ∑ i, c i z • v i = z) {Λ : Finset ℝ} (hΛ : ∀ μ ∈ Λ, 0 < μ ∧ μ < ω)
    (hmΛ : ∀ i, 0 < m i → m i < ω → m i ∈ Λ) {s : ℝ} (hw : ∀ j, 0 ≤ 1 + s * weight ω Λ j)
    (z : X) :
    ‖partSum c v (fun i => m i = ω) z + s • S (z - partSum c v (fun i => m i = ω) z)‖ ≤
      ‖z‖ := by
  have hT : Tendsto (fun N => avg S ω Λ s N z) atTop
      (𝓝 (partSum c v (fun i => m i = ω) z +
        s • S (z - partSum c v (fun i => m i = ω) z))) := by
    have e : (fun N => avg S ω Λ s N z) = fun N => ∑ i, c i z • avg S ω Λ s N (v i) := by
      funext N
      conv_lhs => rw [← hsum z]
      rw [map_sum]
      simp only [map_smul]
    rw [e]
    have hlim := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ =>
      (tendsto_avg_apply hω hΛ s (hv i) (h0 i) (hm i).1 (hm i).2 (hmΛ i)).const_smul (c i z)
    convert hlim using 2
    rw [sub_partSum hsum, partSum_apply, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [map_smul, smul_smul, mul_comm]
  have hbound : ∀ N : ℕ, ‖avg S ω Λ s N z‖ ≤
      ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (1 + s * weight ω Λ j)) * ‖z‖ := fun N => by
    rw [avg_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
      mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (inv_nonneg.mpr (Nat.cast_nonneg N))
    rw [norm_smul, Real.norm_of_nonneg (hw j), turn_mem_isometries hS ω j z]
  have hmean : HasMean (fun j => 1 + s * weight ω Λ j) 1 :=
    ((hasMean_const 1).add ((hasMean_weight ω Λ).const_mul s)).congr (fun j => rfl) (by ring)
  have hlim : Tendsto (fun N : ℕ =>
      ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (1 + s * weight ω Λ j)) * ‖z‖) atTop (𝓝 ‖z‖) := by
    have h := Tendsto.mul_const ‖z‖ hmean
    rwa [one_mul] at h
  exact le_of_tendsto_of_tendsto' hT.norm hlim hbound

end Projection

open Projection in
/-- **Top-frequency projection and norm bound.** In finite dimension let `ω > 0` and let
`S ∈ Z(X)` be skew for the positive definite form `Q` of `P`, with `Q(Sx, Sx) ≤ ω² Q(x, x)`
for all `x`. Then there are a linear map `Pr` onto vectors with
`S² w = -ω² w`, `Q`-orthogonal along them (`Pr` is the `Q`-orthogonal projection onto the
`ω²`-eigenspace of `-S²`), and `ε > 0`, such that `Pr` and `Pr ± ε S (1 - Pr)` have norm at
most `1`. -/
theorem exists_projection_bound [FiniteDimensional ℝ X] (P : PosForm X)
    {S : X →L[ℝ] X} (hS : S ∈ skewHermitian X) (hSQ : ∀ x y, P.Q (S x) y = -P.Q x (S y))
    {ω : ℝ} (hω : 0 < ω) (hb : ∀ x, P.Q (S x) (S x) ≤ ω ^ 2 * P.Q x x) :
    ∃ (Pr : X →ₗ[ℝ] X) (ε : ℝ), 0 < ε ∧
      (∀ z, S (S (Pr z)) = -(ω ^ 2) • Pr z) ∧
      (∀ z w, S (S w) = -(ω ^ 2) • w → P.Q (z - Pr z) w = 0) ∧
      (∀ z, ‖Pr z‖ ≤ ‖z‖) ∧
      (∀ z, ‖Pr z + ε • S (z - Pr z)‖ ≤ ‖z‖) ∧
      (∀ z, ‖Pr z - ε • S (z - Pr z)‖ ≤ ‖z‖) := by
  obtain ⟨n, c, v, m, hm, hv, hsum⟩ := exists_eigen_decomp P hSQ hω.le hb
  obtain ⟨Λ, hΛ, hmΛ⟩ : ∃ Λ : Finset ℝ, (∀ μ ∈ Λ, 0 < μ ∧ μ < ω) ∧
      ∀ i, 0 < m i → m i < ω → m i ∈ Λ :=
    ⟨(Finset.univ.image m).filter (fun μ => 0 < μ ∧ μ < ω),
      fun μ hμ => (Finset.mem_filter.mp hμ).2,
      fun i h1 h2 => Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem m (Finset.mem_univ i), h1, h2⟩⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ j, |weight ω Λ j| ≤ K :=
    ⟨∑ μ ∈ Λ, 2 * μ, Finset.sum_nonneg fun μ hμ => by linarith [(hΛ μ hμ).1],
      abs_weight_le ω fun μ hμ => (hΛ μ hμ).1.le⟩
  have h0 : ∀ i, m i = 0 → S (v i) = 0 := fun i hi =>
    eq_zero_of_sq_eq_zero P hSQ (by rw [hv i, hi]; simp)
  have hε : 0 < 1 / (K + 1) := div_pos one_pos (by linarith)
  have key : ∀ s : ℝ, |s| ≤ 1 / (K + 1) → ∀ z, ‖partSum c v (fun i => m i = ω) z +
      s • S (z - partSum c v (fun i => m i = ω) z)‖ ≤ ‖z‖ := by
    intro s hs z
    refine norm_partSum_add_le hS hω hm hv h0 hsum hΛ hmΛ (fun j => ?_) z
    have h2 : |s * weight ω Λ j| ≤ 1 := by
      rw [abs_mul]
      calc |s| * |weight ω Λ j| ≤ 1 / (K + 1) * K :=
            mul_le_mul hs (hK j) (abs_nonneg _) hε.le
        _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
          linarith
    linarith [neg_abs_le (s * weight ω Λ j)]
  refine ⟨partSum c v (fun i => m i = ω), 1 / (K + 1), hε, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [partSum_apply, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hv i]
    split_ifs with h
    · rw [h, smul_comm]
    · simp
  · intro z w hw
    rw [sub_partSum hsum, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · simp
    · rw [map_smul, ContinuousLinearMap.smul_apply,
        form_eq_zero_of_sq P hSQ (hv i) hw ?_, smul_zero]
      intro e
      exact h ((sq_eq_sq₀ (hm i).1 hω.le).mp (neg_inj.mp e))
  · intro z
    have h := key 0 (by rw [abs_zero]; exact hε.le) z
    rwa [zero_smul, add_zero] at h
  · exact key _ (abs_of_pos hε).le
  · intro z
    have h := key (-(1 / (K + 1))) (by rw [abs_neg, abs_of_pos hε]) z
    rwa [neg_smul, ← sub_eq_add_neg] at h

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
