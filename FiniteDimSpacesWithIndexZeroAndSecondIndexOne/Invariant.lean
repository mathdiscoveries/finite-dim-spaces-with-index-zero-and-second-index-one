/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Isometry
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.Units

/-! An inner product on `X` invariant under every linear isometry.

The isometries of a finite-dimensional `X` are invertible, so they form a subgroup of the units
of `L(X)`; it is compact, being homeomorphic to the compact set `Iso(X)`. Averaging the
Euclidean inner product `⟪e (g⁻¹ x), e (g⁻¹ y)⟫` (for a linear equivalence `e` with a Euclidean
space) over this group against a Haar measure gives a symmetric positive definite form `Q` with
`Q (g x) (g y) = Q x y` for every isometry `g`. For `S ∈ Z(X)` every `e^{tS}` is an isometry, so
`t ↦ Q (e^{tS} x) (e^{tS} y)` is constant and its derivative at `0` gives
`Q (S x) y + Q x (S y) = 0`: `S` is skew for `Q`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

open MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In finite dimension every isometry is invertible in `L(X)`. -/
theorem exists_unit_eq_of_mem_isometries [FiniteDimensional ℝ X] {g : X →L[ℝ] X}
    (hg : g ∈ isometries X) : ∃ u : (X →L[ℝ] X)ˣ, (u : X →L[ℝ] X) = g := by
  have hinj : Function.Injective g := fun a b h => by
    have e : ‖a - b‖ = 0 := by rw [← hg (a - b), map_sub, h, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp e)
  let e : X ≃L[ℝ] X :=
    (LinearEquiv.ofInjectiveEndo (g : X →ₗ[ℝ] X) hinj).toContinuousLinearEquiv
  have he : ∀ x, e x = g x := fun _ => rfl
  refine ⟨⟨g, e.symm, ?_, ?_⟩, rfl⟩
  · ext x
    show g (e.symm x) = x
    rw [← he]
    exact e.apply_symm_apply x
  · ext x
    show e.symm (g x) = x
    rw [← he]
    exact e.symm_apply_apply x

variable (X) in
/-- The isometries as a subgroup of the units of `L(X)`. -/
def isometryUnits : Subgroup (X →L[ℝ] X)ˣ where
  carrier := {u | (u : X →L[ℝ] X) ∈ isometries X}
  mul_mem' ha hb := mul_mem_isometries ha hb
  one_mem' := one_mem_isometries
  inv_mem' {u} hu x := by
    have h := hu ((↑u⁻¹ : X →L[ℝ] X) x)
    rwa [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply,
      eq_comm] at h

theorem isCompact_isometryUnits [FiniteDimensional ℝ X] :
    IsCompact (isometryUnits X : Set (X →L[ℝ] X)ˣ) := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
  have himage : Units.val '' (isometryUnits X : Set (X →L[ℝ] X)ˣ) = isometries X := by
    ext g
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hg
      obtain ⟨u, rfl⟩ := exists_unit_eq_of_mem_isometries hg
      exact ⟨u, hg, rfl⟩
  rw [himage]
  exact isCompact_isometries

/-- Averaging a Euclidean inner product over a compact group `G` acting on `X` through `ρ` gives
a symmetric positive definite `G`-invariant form. -/
theorem exists_form_invariant_of_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [FiniteDimensional ℝ X]
    (ρ : G →* (X →L[ℝ] X)) (hρ : Continuous ρ) :
    ∃ Q : X →L[ℝ] X →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧ (∀ x, x ≠ 0 → 0 < Q x x) ∧
      ∀ h : G, ∀ x y, Q (ρ h x) (ρ h y) = Q x y := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let eq : X ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) := toEuclidean
  let A : G → X →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) := fun g =>
    (eq : X →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ X))).comp (ρ g⁻¹)
  let B : G → X →L[ℝ] X →L[ℝ] ℝ := fun g => (innerSL ℝ).bilinearComp (A g) (A g)
  have hB : ∀ g x y, B g x y = inner ℝ (eq (ρ g⁻¹ x)) (eq (ρ g⁻¹ y)) := fun _ _ _ => rfl
  have h1 : ∀ z : X, Continuous fun g : G => eq (ρ g⁻¹ z) := fun z =>
    eq.continuous.comp ((hρ.comp continuous_inv).clm_apply continuous_const)
  have hc : ∀ x y, Continuous fun g => B g x y := fun x y => by
    simp only [hB]
    exact (h1 x).inner (h1 y)
  have hBx : ∀ x, Continuous fun g => B g x := fun x =>
    (continuous_clm_apply (f := fun g => B g x)).mpr (hc x)
  have hBc : Continuous B := (continuous_clm_apply (f := B)).mpr hBx
  have hQ : ∀ x y, (∫ g, B g ∂μ) x y = ∫ g, B g x y ∂μ := fun x y => by
    rw [ContinuousLinearMap.integral_apply
        (hBc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ContinuousLinearMap.integral_apply
        ((hBx x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine ⟨∫ g, B g ∂μ, fun x y => ?_, fun x hx => ?_, fun h x y => ?_⟩
  · rw [hQ, hQ]
    congr 1
    funext g
    rw [hB, hB]
    exact real_inner_comm _ _
  · have hne : ∀ g : G, eq (ρ g⁻¹ x) ≠ 0 := by
      intro g h0
      apply hx
      have h2 : ρ g⁻¹ x = 0 := by simpa using congrArg eq.symm h0
      calc x = ρ g (ρ g⁻¹ x) := by
            rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one,
              ContinuousLinearMap.one_apply]
        _ = 0 := by rw [h2, map_zero]
    have hnn : (0 : G → ℝ) ≤ fun g => B g x x := fun g => by
      show 0 ≤ B g x x
      rw [hB]
      exact real_inner_self_nonneg
    have hsupp : Function.support (fun g => B g x x) = Set.univ :=
      Set.eq_univ_of_forall fun g => by
        rw [Function.mem_support, hB, real_inner_self_eq_norm_sq]
        exact (pow_pos (norm_pos_iff.mpr (hne g)) 2).ne'
    rw [hQ, integral_pos_iff_support_of_nonneg hnn
      ((hc x x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hsupp]
    exact isOpen_univ.measure_pos μ Set.univ_nonempty
  · rw [hQ, hQ, ← integral_mul_left_eq_self (μ := μ) (fun g => B g x y) h⁻¹]
    simp only [hB, mul_inv_rev, inv_inv, map_mul, ContinuousLinearMap.mul_apply]

/-- **An `Iso(X)`-invariant inner product.** A finite-dimensional real normed space carries a
symmetric positive definite continuous bilinear form invariant under every linear isometry. -/
theorem exists_invariant_form [FiniteDimensional ℝ X] :
    ∃ Q : X →L[ℝ] X →L[ℝ] ℝ, (∀ x y, Q x y = Q y x) ∧ (∀ x, x ≠ 0 → 0 < Q x x) ∧
      ∀ g ∈ isometries X, ∀ x y, Q (g x) (g y) = Q x y := by
  have : CompactSpace (isometryUnits X) :=
    isCompact_iff_compactSpace.mp isCompact_isometryUnits
  obtain ⟨Q, hsymm, hpos, hinv⟩ := exists_form_invariant_of_compact
    ((Units.coeHom (X →L[ℝ] X)).comp (isometryUnits X).subtype)
    (Units.continuous_val.comp continuous_subtype_val)
  refine ⟨Q, hsymm, hpos, fun g hg x y => ?_⟩
  obtain ⟨u, rfl⟩ := exists_unit_eq_of_mem_isometries hg
  exact hinv ⟨u, hg⟩ x y

/-- **Operators of numerical radius zero are skew for an invariant form.** If `Q` is invariant
under every isometry and `S ∈ Z(X)`, then `Q (S x) y = -Q x (S y)`. -/
theorem form_skew_of_invariant [FiniteDimensional ℝ X] {Q : X →L[ℝ] X →L[ℝ] ℝ}
    (hinv : ∀ g ∈ isometries X, ∀ x y, Q (g x) (g y) = Q x y) {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) (x y : X) : Q (S x) y = -Q x (S y) := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hE := hasDerivAt_exp_smul_const (𝕂 := ℝ) S 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hE
  have hx := hE.clm_apply (hasDerivAt_const (0 : ℝ) x)
  have hy := hE.clm_apply (hasDerivAt_const (0 : ℝ) y)
  rw [map_zero, add_zero] at hx hy
  have hd := (HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) Q.hasFDerivAt hx).clm_apply hy
  have hc : HasDerivAt
      (fun t : ℝ => Q (NormedSpace.exp (t • S) x) (NormedSpace.exp (t • S) y)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (Q x y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t =>
        hinv _ (exp_mem_isometries (smul_mem_skewHermitian t hS)) x y)
  have h0 := hd.unique hc
  simp only [zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply,
    Function.comp_apply] at h0
  linarith

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
