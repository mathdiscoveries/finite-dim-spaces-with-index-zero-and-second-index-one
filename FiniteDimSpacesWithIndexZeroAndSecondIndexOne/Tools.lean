/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Frame
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.DualForm
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Reformulations
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.QSpace

/-! Shared variational and numerical-radius tools for the primal and dual face steps.

* `exists_state_eq_numericalRadius` (A6): on a nonzero finite-dimensional space the numerical
  radius is attained at a state.
* `half_add_le_numericalRadius`: when `n'(X) = 1`, an average of two rank-one functionals
  `x ⊗ f` with `‖x‖, ‖f‖ ≤ 1` that vanishes on `Z(X)` bounds `v(T)` from below.
* `exists_nhds_face` (A5): let `φ, k` be continuous with `φ ≤ 1` on a compact set and `|k| ≤ 1`
  on its face `{φ = 1}`. For every `δ > 0`, `|k| ≤ 1 + δ` on the set wherever `φ` is sufficiently
  close to `1`.
* `exists_norm_le_sqrt_Q` (A1): in finite dimension, for a continuous positive definite symmetric
  bilinear form `Q`, some `M > 0` satisfies `‖x‖ ≤ M √(Q(x,x))` for every `x`.
* `Frame.eps_abs_le` (C3): consequence (S) of the Step 4 maps. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem apply_le_one {κ : StrongDual ℝ X} (hκ : ‖κ‖ ≤ 1) {v : X} (hv : ‖v‖ ≤ 1) : κ v ≤ 1 :=
  calc κ v ≤ |κ v| := le_abs_self _
    _ = ‖κ v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖κ‖ * ‖v‖ := κ.le_opNorm v
    _ ≤ 1 * 1 := mul_le_mul hκ hv (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem abs_apply_le {κ : StrongDual ℝ X} (hκ : ‖κ‖ ≤ 1) (v : X) : |κ v| ≤ ‖v‖ :=
  calc |κ v| = ‖κ v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖κ‖ * ‖v‖ := κ.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hκ (norm_nonneg _)
    _ = ‖v‖ := one_mul _

/-- **A6.** On a nonzero finite-dimensional space the numerical radius is attained at a state. -/
theorem exists_state_eq_numericalRadius [FiniteDimensional ℝ X] [Nontrivial X]
    (T : X →L[ℝ] X) : ∃ z κ, IsState z κ ∧ |κ (T z)| = numericalRadius T := by
  let S0 : Set (X × StrongDual ℝ X) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.2 p.1 = 1}
  have hclosed : IsClosed S0 :=
    (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_eq (continuous_norm.comp continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_snd.clm_apply continuous_fst) continuous_const))
  have hsub : S0 ⊆ Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : StrongDual ℝ X) 1 :=
    fun p hp => ⟨mem_closedBall_zero_iff.mpr hp.1.le, mem_closedBall_zero_iff.mpr hp.2.1.le⟩
  have hS0 : IsCompact S0 :=
    ((isCompact_closedBall _ 1).prod (isCompact_closedBall _ 1)).of_isClosed_subset hclosed hsub
  obtain ⟨x, f, h⟩ := exists_state (X := X)
  have hc : Continuous fun p : X × StrongDual ℝ X => |p.2 (T p.1)| :=
    (continuous_snd.clm_apply (T.continuous.comp continuous_fst)).abs
  have hne : S0.Nonempty := ⟨(x, f), h⟩
  obtain ⟨p, hp, hmax⟩ := hS0.exists_isMaxOn hne hc.continuousOn
  refine ⟨p.1, p.2, hp, le_antisymm (le_numericalRadius T hp) ?_⟩
  unfold numericalRadius
  refine csSup_le ⟨|f (T x)|, x, f, h, rfl⟩ ?_
  rintro r ⟨x', f', h', rfl⟩
  exact hmax (show (x', f') ∈ S0 from h')

/-- **The lower bound of Steps 6 and 7.** When `n'(X) = 1`, the average of `x₁ ⊗ f₁` and
`x₂ ⊗ f₂` (all of norm at most `1`) lies in `B_π`; if it vanishes on `Z(X)` it bounds `v`. -/
theorem half_add_le_numericalRadius [Nontrivial X] (hv : secondNumericalIndex X = 1)
    {x₁ x₂ : X} {f₁ f₂ : StrongDual ℝ X} (h₁ : ‖x₁‖ ≤ 1) (h₂ : ‖x₂‖ ≤ 1) (g₁ : ‖f₁‖ ≤ 1)
    (g₂ : ‖f₂‖ ≤ 1) (hZ : ∀ S ∈ skewHermitian X, f₁ (S x₁) + f₂ (S x₂) = 0)
    (T : X →L[ℝ] X) : (f₁ (T x₁) + f₂ (T x₂)) / 2 ≤ numericalRadius T := by
  set u : StrongDual ℝ (X →L[ℝ] X) := (1 / 2 : ℝ) • tensor x₁ f₁ + (1 / 2 : ℝ) • tensor x₂ f₂
  have hm : ∀ (x : X) (f : StrongDual ℝ X), ‖x‖ ≤ 1 → ‖f‖ ≤ 1 → tensor x f ∈ projBall X := by
    intro x f hx hf
    unfold projBall
    exact subset_convexHull ℝ _ ⟨x, f, hx, hf, rfl⟩
  have hu : u ∈ projBall X := by
    have h1 := hm x₁ f₁ h₁ g₁
    have h2 := hm x₂ f₂ h₂ g₂
    unfold projBall at h1 h2 ⊢
    exact convex_convexHull ℝ _ h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have happ : ∀ S, u S = (f₁ (S x₁) + f₂ (S x₂)) / 2 := fun S => by
    simp only [u, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, tensor_apply,
      smul_eq_mul]
    ring
  have hz : u ∈ skewAnnihilator X := fun S hS => by rw [happ, hZ S hS, zero_div]
  have := apply_le_infDist hu hz T
  rw [← (secondNumericalIndex_eq_one_iff.mp hv) T, happ] at this
  exact this

/-- **A5.** Let `φ, k` be continuous with `φ ≤ 1` on a compact set and `|k| ≤ 1` on its face
`{φ = 1}`. For every `δ > 0`, `|k| ≤ 1 + δ` on the set wherever `φ` is sufficiently close to `1`. -/
theorem exists_nhds_face {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {φ k : E → ℝ} (hφ : Continuous φ) (hk : Continuous k) (hφ1 : ∀ z ∈ K, φ z ≤ 1)
    (hface : ∀ z ∈ K, φ z = 1 → |k z| ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ζ0 > 0, ∀ z ∈ K, 1 - ζ0 ≤ φ z → |k z| ≤ 1 + δ := by
  set Kδ := K ∩ {z | 1 + δ ≤ |k z|} with hKδ
  have hKδc : IsCompact Kδ :=
    hK.inter_right (isClosed_le continuous_const (continuous_abs.comp hk))
  rcases Kδ.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun z hz _ => ?_⟩
    by_contra hc
    push_neg at hc
    have hm : z ∈ Kδ := ⟨hz, hc.le⟩
    rw [h0] at hm
    exact hm
  · obtain ⟨z0, hz0, hmax⟩ := hKδc.exists_isMaxOn hne hφ.continuousOn
    have hlt : φ z0 < 1 := lt_of_le_of_ne (hφ1 z0 hz0.1) fun he => by
      have := hface z0 hz0.1 he
      have := hz0.2
      simp only [Set.mem_setOf_eq] at this
      linarith
    refine ⟨(1 - φ z0) / 2, by linarith, fun z hz hφz => ?_⟩
    by_contra hc
    push_neg at hc
    have : φ z ≤ φ z0 := hmax (show z ∈ Kδ from ⟨hz, hc.le⟩)
    linarith

/-- **A1.** In finite dimension the norm is bounded by a multiple of the norm induced by any
continuous positive definite symmetric bilinear form `Q`. -/
theorem exists_norm_le_sqrt_Q [FiniteDimensional ℝ X] (P : PosForm X) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖x‖ ≤ M * Real.sqrt (P.Q x x) := by
  let E : QSpace P →L[ℝ] X :=
    LinearMap.toContinuousLinearMap (QSpace.equiv P).symm.toLinearMap
  refine ⟨‖E‖ + 1, by positivity, fun x => ?_⟩
  have hx : E (QSpace.equiv P x) = x := (QSpace.equiv P).symm_apply_apply x
  have hn : ‖QSpace.equiv P x‖ = Real.sqrt (P.Q x x) := by
    rw [norm_eq_sqrt_real_inner, QSpace.inner_equiv]
  calc ‖x‖ = ‖E (QSpace.equiv P x)‖ := by rw [hx]
    _ ≤ ‖E‖ * ‖QSpace.equiv P x‖ := E.le_opNorm _
    _ ≤ (‖E‖ + 1) * Real.sqrt (P.Q x x) := by
        rw [hn]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

namespace Frame

/-- The `PosForm` of a frame. -/
def posForm (F : Frame X) : PosForm X := ⟨F.Q, F.symm, F.pos⟩

/-- **C3, consequence (S).** For `z ∈ B`, `κ ∈ B*` with `κ (S z) = 0`:
`ε |κ (S (P z))| ≤ 1 - κ (P z)`. -/
theorem eps_abs_le (F : Frame X) {z : X} (hz : ‖z‖ ≤ 1) {κ : StrongDual ℝ X} (hκ : ‖κ‖ ≤ 1)
    (hS : κ (F.S z) = 0) : F.ε * |κ (F.S (F.Pr z))| ≤ 1 - κ (F.Pr z) := by
  have h1 := apply_le_one hκ ((F.pr_add z).trans hz)
  have h2 := apply_le_one hκ ((F.pr_sub z).trans hz)
  rw [map_add, map_smul, map_sub, map_sub, hS, smul_eq_mul] at h1
  rw [map_sub, map_smul, map_sub, map_sub, hS, smul_eq_mul] at h2
  have hε := F.hε
  rcases abs_cases (κ (F.S (F.Pr z))) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith

end Frame

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
