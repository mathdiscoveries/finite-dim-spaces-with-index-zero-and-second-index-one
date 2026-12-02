/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The scalar variational lemma for rank-two operators, with explicit constants.

A state that nearly attains `v(T_a) ≥ √(1 + a²)` for the rank-two operator `T_a` of Steps 6 and 7
gives numbers `p, q ∈ [0, 1/2]`, `t, τ` with `|τ| ≤ 1 + δ`, `t² ≤ 2p` and
`(1 - p)(1 - q) + a τ t ≥ √(1 + a²)`. Then `p` and `q` are of order `a²`, `|t| ≥ a/2`, and
`2p - t²` is small against `a²`. The bound `ρ² = a²/2 + 8δ` is written out. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

/-- `√(1 + a²) ≥ 1 + a²/2 - a⁴/8` for `0 ≤ a ≤ 1`. -/
theorem one_add_sq_div_two_le_sqrt {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    1 + a ^ 2 / 2 - a ^ 4 / 8 ≤ Real.sqrt (1 + a ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h2 : a ^ 2 ≤ 1 := by nlinarith
  have h0 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith [mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h2)]

/-- **The scalar lemma** (route D2). Every step is `linarith` over explicit products. -/
theorem scalar_bound {a δ p q t τ : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 16) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hτ : |τ| ≤ 1 + δ) (ht : t ^ 2 ≤ 2 * p)
    (h : Real.sqrt (1 + a ^ 2) ≤ (1 - p) * (1 - q) + a * τ * t) :
    p ≤ 9 / 8 * a ^ 2 ∧ q ≤ a ^ 2 * (a ^ 2 / 2 + 8 * δ) ∧ a / 2 ≤ |t| ∧
      2 * p - t ^ 2 ≤ a ^ 2 * (a ^ 2 / 2 + 8 * δ) := by
  have hw := one_add_sq_div_two_le_sqrt ha.le (by linarith)
  have hs0 : 0 ≤ Real.sqrt (2 * p) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (2 * p) ^ 2 = 2 * p := Real.sq_sqrt (by linarith)
  have hts : |t| ≤ Real.sqrt (2 * p) := Real.abs_le_sqrt ht
  generalize Real.sqrt (2 * p) = s at hs0 hs2 hts
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hδ1 : 0 ≤ 1 + δ := by linarith
  have hτt : a * τ * t ≤ a * ((1 + δ) * |t|) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    calc τ * t ≤ |τ * t| := le_abs_self _
      _ = |τ| * |t| := abs_mul τ t
      _ ≤ (1 + δ) * |t| := mul_le_mul_of_nonneg_right hτ ht0
  have ha2 : a ^ 2 ≤ 1 / 4 := by
    have := mul_le_mul ha' ha' ha.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have ha4 : a ^ 4 ≤ a ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left ha2 (sq_nonneg a)
    linarith
  have hqp : 0 ≤ q * (1 - p) := mul_nonneg hq (by linarith)
  have hmain : a ^ 2 / 2 - a ^ 4 / 8 ≤ -p - q * (1 - p) + a * ((1 + δ) * |t|) := by
    linarith
  -- (†)
  have hdag : q * (1 - p) + (s - a) ^ 2 / 2 ≤ a ^ 4 / 8 + a * δ * s := by
    have : a * ((1 + δ) * |t|) ≤ a * ((1 + δ) * s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hts hδ1) ha.le
    linarith
  -- `5a/8 ≤ s ≤ 3a/2`
  have hquad : (s - 5 / 8 * a) * (s - 3 / 2 * a) ≤ 0 := by
    have h1 : a * s * δ ≤ a * s * (1 / 16) :=
      mul_le_mul_of_nonneg_left hδ' (mul_nonneg ha.le hs0)
    linarith
  have hsu : s ≤ 3 / 2 * a := by
    by_contra hc
    push_neg at hc
    have := mul_pos (by linarith : 0 < s - 5 / 8 * a) (by linarith : 0 < s - 3 / 2 * a)
    linarith
  have hsl : 5 / 8 * a ≤ s := by
    by_contra hc
    push_neg at hc
    have := mul_pos_of_neg_of_neg (by linarith : s - 5 / 8 * a < 0)
      (by linarith : s - 3 / 2 * a < 0)
    linarith
  have h1 : p ≤ 9 / 8 * a ^ 2 := by
    have := mul_le_mul hsu hsu hs0 (by linarith)
    linarith
  have hL : p + a ^ 2 / 2 - a ^ 4 / 8 ≤ a * ((1 + δ) * |t|) := by linarith
  have hpl : 25 / 128 * a ^ 2 ≤ p := by
    have := mul_le_mul hsl hsl (by linarith) hs0
    linarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · -- (2)
    have h3 : a * δ * s ≤ a * δ * (3 / 2 * a) := mul_le_mul_of_nonneg_left hsu (mul_nonneg ha.le hδ)
    have h4 : q * (1 - p) ≤ a ^ 4 / 8 + 3 / 2 * δ * a ^ 2 := by
      linarith [sq_nonneg (s - a)]
    have h5 : 0 ≤ q * (1 - 2 * p) := mul_nonneg hq (by linarith)
    linarith [pow_nonneg ha.le 4, mul_nonneg hδ (sq_nonneg a)]
  · -- (3)
    have h6 : 85 / 128 * a ^ 2 ≤ a * ((1 + δ) * |t|) := by linarith
    have h7 : 85 / 128 * a ≤ (1 + δ) * |t| := by
      by_contra hc
      push_neg at hc
      have := mul_lt_mul_of_pos_left hc ha
      linarith
    have h8 : (1 + δ) * |t| ≤ 17 / 16 * |t| :=
      mul_le_mul_of_nonneg_right (by linarith) ht0
    linarith
  · -- (4)
    have hL0 : 0 ≤ p + a ^ 2 / 2 - a ^ 4 / 8 := by linarith [sq_nonneg a]
    have hX0 : 0 ≤ a * ((1 + δ) * |t|) := mul_nonneg ha.le (mul_nonneg hδ1 ht0)
    have hsq : (p + a ^ 2 / 2 - a ^ 4 / 8) * (p + a ^ 2 / 2 - a ^ 4 / 8) ≤
        (1 + δ) ^ 2 * a ^ 2 * t ^ 2 := by
      have := mul_le_mul hL hL hL0 hX0
      have e : a * ((1 + δ) * |t|) * (a * ((1 + δ) * |t|)) = (1 + δ) ^ 2 * a ^ 2 * t ^ 2 := by
        rw [← sq_abs t]; ring
      linarith
    have hamgm : 2 * p * a ^ 2 ≤ (p + a ^ 2 / 2) ^ 2 := by linarith [sq_nonneg (p - a ^ 2 / 2)]
    have hML : (p + a ^ 2 / 2) ^ 2 - (p + a ^ 2 / 2 - a ^ 4 / 8) * (p + a ^ 2 / 2 - a ^ 4 / 8) ≤
        a ^ 4 * (p + a ^ 2 / 2) / 4 := by
      linarith [sq_nonneg (a ^ 4)]
    have hM : p + a ^ 2 / 2 ≤ 13 / 8 * a ^ 2 := by linarith
    have hM0 : 0 ≤ p + a ^ 2 / 2 := by linarith [sq_nonneg a]
    have hM2' : (p + a ^ 2 / 2) ^ 2 ≤ 169 / 64 * a ^ 4 := by
      have := mul_le_mul hM hM hM0 (by positivity)
      linarith
    have hδ2 : 2 * δ + δ ^ 2 ≤ 33 / 16 * δ := by
      have := mul_le_mul_of_nonneg_left hδ' hδ
      linarith
    have hM2 : (p + a ^ 2 / 2) ^ 2 * (2 * δ + δ ^ 2) ≤ 8 * δ * a ^ 4 := by
      have := mul_le_mul hM2' hδ2 (add_nonneg (by linarith) (sq_nonneg δ)) (by positivity)
      linarith [mul_nonneg (pow_nonneg ha.le 4) hδ]
    have hMa : a ^ 4 * (p + a ^ 2 / 2) / 4 ≤ a ^ 4 * (a ^ 2 / 2) := by
      have := mul_le_mul_of_nonneg_left hM (pow_nonneg ha.le 4)
      linarith [pow_nonneg ha.le 6]
    have e1 : (1 + δ) ^ 2 * (2 * p * a ^ 2) ≤ (1 + δ) ^ 2 * (p + a ^ 2 / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hamgm (sq_nonneg _)
    have hkey : (1 + δ) ^ 2 * (a ^ 2 * (2 * p - t ^ 2)) ≤
        a ^ 2 * (a ^ 2 * (a ^ 2 / 2 + 8 * δ)) := by
      linarith
    have hge : 1 ≤ (1 + δ) ^ 2 := by linarith [sq_nonneg δ]
    have hR : 0 ≤ a ^ 2 * (a ^ 2 * (a ^ 2 / 2 + 8 * δ)) :=
      mul_nonneg (sq_nonneg a) (mul_nonneg (sq_nonneg a) (by linarith [sq_nonneg a]))
    have hD : a ^ 2 * (2 * p - t ^ 2) ≤ a ^ 2 * (a ^ 2 * (a ^ 2 / 2 + 8 * δ)) := by
      rcases le_or_gt (a ^ 2 * (2 * p - t ^ 2)) 0 with hn | hn
      · linarith
      · have := le_mul_of_one_le_left hn.le hge
        linarith
    exact le_of_mul_le_mul_left hD (by positivity)

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
