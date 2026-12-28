/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Reformulations
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.ConvexCompact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Group.Pointwise

/-! The dual form shared by the proofs on file of KLMM Problem 10.5 in finite dimensions.

On `L(X)` write `(x ⊗ f)(T) = f (T x)`. Let `B_π` be the convex hull of the `x ⊗ f` with
`‖x‖, ‖f‖ ≤ 1`, `St` the set of `x ⊗ f` with `(x, f)` a state, and `Z(X)^⊥` the functionals on
`L(X)` vanishing on `Z(X)`. The numerical radius is the support function of the absolutely convex
hull `aconv(St) = conv(St ∪ -St)`, and `dist(·, Z(X))` that of `B_π ∩ Z(X)^⊥`. Hence, for a nonzero
finite-dimensional real normed space `X`, `n'(X) = 1` if and only if
`B_π ∩ Z(X)^⊥ = aconv(St)`; the inclusion `⊇` always
holds. Along the way: `B_π` is the closed unit ball of the dual of `L(X)`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

open scoped Pointwise

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The rank-one functional `x ⊗ f : T ↦ f (T x)` on `L(X)`. -/
noncomputable def tensor (x : X) (f : StrongDual ℝ X) : StrongDual ℝ (X →L[ℝ] X) :=
  f.comp (ContinuousLinearMap.apply ℝ X x)

@[simp] theorem tensor_apply (x : X) (f : StrongDual ℝ X) (T : X →L[ℝ] X) :
    tensor x f T = f (T x) := rfl

theorem tensor_neg (x : X) (f : StrongDual ℝ X) : tensor x (-f) = -tensor x f :=
  ContinuousLinearMap.ext fun _ => rfl

theorem continuous_tensor :
    Continuous fun p : X × StrongDual ℝ X => tensor p.1 p.2 :=
  continuous_snd.clm_comp ((ContinuousLinearMap.apply ℝ X).continuous.comp continuous_fst)

variable (X) in
/-- `B_π`: the convex hull of the `x ⊗ f` with `‖x‖ ≤ 1` and `‖f‖ ≤ 1`. -/
noncomputable def projBall : Set (StrongDual ℝ (X →L[ℝ] X)) :=
  convexHull ℝ {u | ∃ (x : X) (f : StrongDual ℝ X), ‖x‖ ≤ 1 ∧ ‖f‖ ≤ 1 ∧ u = tensor x f}

variable (X) in
/-- `St`: the `x ⊗ f` with `(x, f)` a state. -/
def stateTensors : Set (StrongDual ℝ (X →L[ℝ] X)) :=
  {u | ∃ (x : X) (f : StrongDual ℝ X), IsState x f ∧ u = tensor x f}

variable (X) in
/-- `Z(X)^⊥`: the functionals on `L(X)` vanishing on `Z(X)`. -/
def skewAnnihilator : Set (StrongDual ℝ (X →L[ℝ] X)) :=
  {u | ∀ S ∈ skewHermitian X, u S = 0}

variable (X) in
/-- `aconv(St) = conv(St ∪ -St)`. -/
noncomputable def absConvStates : Set (StrongDual ℝ (X →L[ℝ] X)) :=
  convexHull ℝ (stateTensors X ∪ -stateTensors X)

/-! ### Bounds on the two sets -/

theorem convex_band {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : V) (c : ℝ) :
    Convex ℝ {u : StrongDual ℝ V | -c ≤ u T ∧ u T ≤ c} := by
  intro u hu w hw a b ha hb hab
  simp only [Set.mem_setOf_eq, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hu hw ⊢
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hu.1 ha
  have h2 := mul_le_mul_of_nonneg_left hu.2 ha
  have h3 := mul_le_mul_of_nonneg_left hw.1 hb
  have h4 := mul_le_mul_of_nonneg_left hw.2 hb
  constructor <;> nlinarith

/-- Every `u ∈ aconv(St)` has `|u T| ≤ v(T)`. -/
theorem abs_apply_le_of_mem_absConvStates {u : StrongDual ℝ (X →L[ℝ] X)}
    (hu : u ∈ absConvStates X) (T : X →L[ℝ] X) : |u T| ≤ numericalRadius T := by
  have hsub : stateTensors X ∪ -stateTensors X ⊆
      {u : StrongDual ℝ (X →L[ℝ] X) | -numericalRadius T ≤ u T ∧ u T ≤ numericalRadius T} := by
    rintro w (⟨x, f, h, rfl⟩ | hw)
    · exact abs_le.mp (le_numericalRadius T h)
    · obtain ⟨x, f, h, hw'⟩ := Set.mem_neg.mp hw
      have hb := abs_le.mp (le_numericalRadius T h)
      have hw'' : w = -tensor x f := by rw [← hw', neg_neg]
      show -numericalRadius T ≤ w T ∧ w T ≤ numericalRadius T
      rw [hw'', ContinuousLinearMap.neg_apply, tensor_apply]
      constructor <;> linarith [hb.1, hb.2]
  exact abs_le.mpr (convexHull_min hsub (convex_band T _) hu)

/-- Every `u ∈ B_π` has `|u S| ≤ ‖S‖`. -/
theorem abs_apply_le_of_mem_projBall {u : StrongDual ℝ (X →L[ℝ] X)} (hu : u ∈ projBall X)
    (S : X →L[ℝ] X) : |u S| ≤ ‖S‖ := by
  have hsub : {u | ∃ (x : X) (f : StrongDual ℝ X), ‖x‖ ≤ 1 ∧ ‖f‖ ≤ 1 ∧ u = tensor x f} ⊆
      {u : StrongDual ℝ (X →L[ℝ] X) | -‖S‖ ≤ u S ∧ u S ≤ ‖S‖} := by
    rintro w ⟨x, f, hx, hf, rfl⟩
    have hb : |f (S x)| ≤ ‖S‖ := by
      calc |f (S x)| = ‖f (S x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖S x‖ := f.le_opNorm _
        _ ≤ 1 * (‖S‖ * 1) := mul_le_mul hf
            ((S.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
            (norm_nonneg _) zero_le_one
        _ = ‖S‖ := by ring
    exact abs_le.mp hb
  exact abs_le.mpr (convexHull_min hsub (convex_band S _) hu)

theorem norm_le_one_of_mem_projBall {u : StrongDual ℝ (X →L[ℝ] X)} (hu : u ∈ projBall X) :
    ‖u‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S => by
    rw [one_mul, Real.norm_eq_abs]
    exact abs_apply_le_of_mem_projBall hu S

theorem convex_skewAnnihilator : Convex ℝ (skewAnnihilator X) := by
  intro u hu w hw a b _ _ _ S hS
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, hu S hS, hw S hS, smul_zero, smul_zero, add_zero]

/-- Always `aconv(St) ⊆ B_π ∩ Z(X)^⊥`. -/
theorem absConvStates_subset : absConvStates X ⊆ projBall X ∩ skewAnnihilator X := by
  refine convexHull_min ?_ ((convex_convexHull ℝ _).inter convex_skewAnnihilator)
  have hst : ∀ {x : X} {f : StrongDual ℝ X}, IsState x f →
      tensor x f ∈ projBall X ∩ skewAnnihilator X := fun {x f} h =>
    ⟨subset_convexHull ℝ _ ⟨x, f, h.1.le, h.2.1.le, rfl⟩, fun S hS => by
      have hS' : numericalRadius S = 0 := hS
      have e := le_numericalRadius S h
      rw [hS'] at e
      exact abs_nonpos_iff.mp e⟩
  rintro w (⟨x, f, h, rfl⟩ | hw)
  · exact hst h
  · obtain ⟨x, f, h, hw'⟩ := Set.mem_neg.mp hw
    have hw'' : w = tensor x (-f) := by rw [tensor_neg, ← hw', neg_neg]
    rw [hw'']
    refine ⟨subset_convexHull ℝ _ ⟨x, -f, h.1.le, by rw [norm_neg]; exact h.2.1.le, rfl⟩,
      fun S hS => ?_⟩
    rw [tensor_neg, ContinuousLinearMap.neg_apply, (hst h).2 S hS, neg_zero]

/-- Every `u ∈ B_π ∩ Z(X)^⊥` has `u T ≤ dist(T, Z(X))`. -/
theorem apply_le_infDist {u : StrongDual ℝ (X →L[ℝ] X)} (hu : u ∈ projBall X)
    (hz : u ∈ skewAnnihilator X) (T : X →L[ℝ] X) :
    u T ≤ Metric.infDist T (skewHermitian X) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨K, hK, hd⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem_skewHermitian⟩).mp hlt
  have e : u T = u (T - K) := by rw [map_sub, hz K hK, sub_zero]
  have hb := (le_abs_self (u (T - K))).trans (abs_apply_le_of_mem_projBall hu (T - K))
  rw [← e, ← dist_eq_norm] at hb
  exact absurd hd (not_lt.mpr hb)

/-! ### Compactness in finite dimension -/

section FiniteDim

variable [FiniteDimensional ℝ X]

theorem isCompact_projBall : IsCompact (projBall X) := by
  apply isCompact_convexHull_of_isCompact
  have hK : IsCompact (Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : StrongDual ℝ X) 1) :=
    (isCompact_closedBall (0 : X) 1).prod (isCompact_closedBall (0 : StrongDual ℝ X) 1)
  convert hK.image continuous_tensor using 1
  ext u
  constructor
  · rintro ⟨x, f, hx, hf, rfl⟩
    exact ⟨(x, f), ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hf⟩, rfl⟩
  · rintro ⟨⟨x, f⟩, ⟨hx, hf⟩, rfl⟩
    exact ⟨x, f, mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hf, rfl⟩

theorem isCompact_stateTensors : IsCompact (stateTensors X) := by
  let S0 : Set (X × StrongDual ℝ X) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.2 p.1 = 1}
  have hclosed : IsClosed S0 :=
    (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_eq (continuous_norm.comp continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_snd.clm_apply continuous_fst) continuous_const))
  have hsub : S0 ⊆ Metric.closedBall (0 : X) 1 ×ˢ Metric.closedBall (0 : StrongDual ℝ X) 1 :=
    fun p hp => ⟨mem_closedBall_zero_iff.mpr hp.1.le, mem_closedBall_zero_iff.mpr hp.2.1.le⟩
  have hS0 : IsCompact S0 :=
    ((isCompact_closedBall _ 1).prod (isCompact_closedBall _ 1)).of_isClosed_subset hclosed hsub
  convert hS0.image continuous_tensor using 1
  ext u
  constructor
  · rintro ⟨x, f, h, rfl⟩
    exact ⟨(x, f), h, rfl⟩
  · rintro ⟨⟨x, f⟩, h, rfl⟩
    exact ⟨x, f, h, rfl⟩

theorem isClosed_absConvStates : IsClosed (absConvStates X) :=
  (isCompact_convexHull_of_isCompact
    (isCompact_stateTensors.union isCompact_stateTensors.neg)).isClosed


/-- `B_π` is the closed unit ball of the dual of `L(X)`: its other inclusion. -/
theorem mem_projBall_of_norm_le {u : StrongDual ℝ (X →L[ℝ] X)} (hu : ‖u‖ ≤ 1) :
    u ∈ projBall X := by
  by_contra hB
  obtain ⟨T, s, hΦB, hΦu⟩ :=
    exists_separating_eval (convex_convexHull ℝ _) isCompact_projBall.isClosed hB
  have hgen : ∀ (x : X) (f : StrongDual ℝ X), ‖x‖ ≤ 1 → ‖f‖ ≤ 1 → f (T x) < s :=
    fun x f hx hf => by
      have e := hΦB (tensor x f) (subset_convexHull ℝ _ ⟨x, f, hx, hf, rfl⟩)
      rwa [tensor_apply] at e
  have hs0 : 0 < s := by
    have e := hgen 0 0 (by simp) (by simp)
    simpa using e
  have hTs : ‖T‖ ≤ s := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hs0.le fun x hx => ?_
    obtain ⟨g, hg, hgx⟩ := exists_dual_le_one (T x)
    rw [← hgx]
    exact (hgen x g hx.le hg).le
  have hΦ : u T ≤ s := by
    calc u T ≤ |u T| := le_abs_self _
      _ = ‖u T‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ * ‖T‖ := u.le_opNorm T
      _ ≤ 1 * s := mul_le_mul hu hTs (norm_nonneg _) zero_le_one
      _ = s := one_mul s
  exact absurd hΦu (not_lt.mpr hΦ)

variable (X) in
/-- `Z(X)` as a submodule of `L(X)`. -/
def skewSubmodule : Submodule ℝ (X →L[ℝ] X) where
  carrier := skewHermitian X
  add_mem' := add_mem_skewHermitian
  zero_mem' := zero_mem_skewHermitian
  smul_mem' c := smul_mem_skewHermitian c

/-- Hahn–Banach on `L(X) / Z(X)`: some `u ∈ B_π ∩ Z(X)^⊥` has `u T = dist(T, Z(X))`. -/
theorem exists_mem_projBall_apply_eq_infDist (T : X →L[ℝ] X) :
    ∃ u ∈ projBall X, u ∈ skewAnnihilator X ∧
      u T = Metric.infDist T (skewHermitian X) := by
  obtain ⟨g, hg, hgT⟩ :=
    exists_dual_le_one (Submodule.Quotient.mk T : (X →L[ℝ] X) ⧸ skewSubmodule X)
  let u : StrongDual ℝ (X →L[ℝ] X) := g.comp (skewSubmodule X).mkQL
  have hu : ∀ S, u S = g (Submodule.Quotient.mk S) := fun S => rfl
  refine ⟨u, mem_projBall_of_norm_le ?_, fun S hS => ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S => ?_
    rw [hu, one_mul]
    calc ‖g (Submodule.Quotient.mk S)‖
        ≤ ‖g‖ * ‖(Submodule.Quotient.mk S : (X →L[ℝ] X) ⧸ skewSubmodule X)‖ := g.le_opNorm _
      _ ≤ 1 * ‖S‖ :=
          mul_le_mul hg (Submodule.Quotient.norm_mk_le _ S)
            (norm_nonneg (Submodule.Quotient.mk S : (X →L[ℝ] X) ⧸ skewSubmodule X)) zero_le_one
      _ = ‖S‖ := one_mul _
  · rw [hu, (Submodule.Quotient.mk_eq_zero (p := skewSubmodule X)).mpr hS, map_zero]
  · rw [hu, hgT]
    exact QuotientAddGroup.norm_mk (S := (skewSubmodule X).toAddSubgroup) T

/-- **The shared dual form.** For a nonzero finite-dimensional real normed space `X`,
`n'(X) = 1` if and only if `B_π ∩ Z(X)^⊥ = aconv(St)`. -/
theorem secondNumericalIndex_eq_one_iff_dualForm [Nontrivial X] :
    secondNumericalIndex X = 1 ↔ projBall X ∩ skewAnnihilator X = absConvStates X := by
  rw [secondNumericalIndex_eq_one_iff]
  constructor
  · intro hv
    refine Set.Subset.antisymm ?_ absConvStates_subset
    rintro u ⟨hub, huz⟩
    by_contra hA
    obtain ⟨T, s, hΦA, hΦu⟩ :=
      exists_separating_eval (convex_convexHull ℝ _) isClosed_absConvStates hA
    have hstate : ∀ (x : X) (f : StrongDual ℝ X), IsState x f → |f (T x)| < s := by
      intro x f h
      have e1 := hΦA (tensor x f) (subset_convexHull ℝ _ (Or.inl ⟨x, f, h, rfl⟩))
      have e2 := hΦA (-tensor x f)
        (subset_convexHull ℝ _ (Or.inr (Set.neg_mem_neg.mpr ⟨x, f, h, rfl⟩)))
      rw [tensor_apply] at e1
      rw [ContinuousLinearMap.neg_apply, tensor_apply] at e2
      exact abs_lt.mpr ⟨by linarith, e1⟩
    have hvs : numericalRadius T ≤ s := by
      obtain ⟨x, f, h⟩ := exists_state (X := X)
      have hs0 : 0 ≤ s := (abs_nonneg _).trans (hstate x f h).le
      exact numericalRadius_le_of hs0 fun x f h => (hstate x f h).le
    have hle := apply_le_infDist hub huz T
    rw [← hv T] at hle
    linarith
  · intro h T
    refine le_antisymm (numericalRadius_le_infDist T) ?_
    obtain ⟨u, hub, huz, huT⟩ := exists_mem_projBall_apply_eq_infDist T
    have hA : u ∈ absConvStates X := by
      rw [← h]
      exact ⟨hub, huz⟩
    have e := (abs_le.mp (abs_apply_le_of_mem_absConvStates hA T)).2
    linarith

end FiniteDim

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
