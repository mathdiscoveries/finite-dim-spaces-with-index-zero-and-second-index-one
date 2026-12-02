/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.StrongTopology

/-! Two finite-dimensional facts used by the dual form: the convex hull of a compact set is
compact (Carathéodory: every point of the hull is a convex combination of `finrank + 1` points of
the set), and every continuous linear functional on the dual is evaluation at a vector. -/

public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

section Hull

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- A point of the convex hull of a nonempty set is a convex combination of
`finrank + 1` points of the set. -/
theorem exists_fin_combination {K : Set E} {k0 : E} (hk0 : k0 ∈ K) {x : E}
    (hx : x ∈ convexHull ℝ K) :
    ∃ (p : Fin (Module.finrank ℝ E + 1) → E) (w : Fin (Module.finrank ℝ E + 1) → ℝ),
      (∀ j, p j ∈ K) ∧ w ∈ stdSimplex ℝ (Fin (Module.finrank ℝ E + 1)) ∧
        ∑ j, w j • p j = x := by
  classical
  obtain ⟨ι, _, z, c, hzK, hai, hc0, hc1, hcx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
    hai.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : ι ↪ Fin (Module.finrank ℝ E + 1) :=
    (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
  let p : Fin (Module.finrank ℝ E + 1) → E := fun j =>
    if h : ∃ i, e i = j then z h.choose else k0
  let w : Fin (Module.finrank ℝ E + 1) → ℝ := fun j =>
    if h : ∃ i, e i = j then c h.choose else 0
  have hpe : ∀ i, p (e i) = z i := fun i => by
    have h : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp only [p, dif_pos h]
    rw [e.injective h.choose_spec]
  have hwe : ∀ i, w (e i) = c i := fun i => by
    have h : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [e.injective h.choose_spec]
  have hw0 : ∀ j, j ∉ Finset.univ.map e → w j = 0 := fun j hj => by
    have h : ¬ ∃ i, e i = j := fun ⟨i, hi⟩ => hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp only [w, dif_neg h]
  have hsum : ∀ F : Fin (Module.finrank ℝ E + 1) → E, (∀ j, w j = 0 → F j = 0) →
      ∑ j, F j = ∑ i, F (e i) := fun F hF => by
    rw [← Finset.sum_map Finset.univ e F]
    exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hF j (hw0 j hj)).symm
  refine ⟨p, w, fun j => ?_, ⟨fun j => ?_, ?_⟩, ?_⟩
  · by_cases h : ∃ i, e i = j
    · simp only [p, dif_pos h]
      exact hzK ⟨_, rfl⟩
    · simp only [p, dif_neg h]
      exact hk0
  · by_cases h : ∃ i, e i = j
    · simp only [w, dif_pos h]
      exact (hc0 _).le
    · simp only [w, dif_neg h]
      exact le_rfl
  · have hs : ∑ j, w j = ∑ i, w (e i) := by
      rw [← Finset.sum_map Finset.univ e w]
      exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hw0 j hj).symm
    rw [hs]
    simp only [hwe]
    exact hc1
  · have hs := hsum (fun j => w j • p j) fun j hj => by simp [hj]
    rw [hs]
    simp only [hpe, hwe]
    exact hcx

/-- In finite dimension the convex hull of a compact set is compact. Stated for any vector
topology, so that it applies with whatever topology instance a caller's goal carries. -/
theorem isCompact_convexHull_of_isCompact [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k0, hk0⟩
  · rw [convexHull_empty]
    exact isCompact_empty
  let n := Module.finrank ℝ E + 1
  let Φ : (Fin n → E) × (Fin n → ℝ) → E := fun q => ∑ j, q.2 j • q.1 j
  have hΦ : Continuous Φ := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp continuous_snd).smul ((continuous_apply j).comp continuous_fst)
  have hD : IsCompact ((Set.univ.pi fun _ : Fin n => K) ×ˢ stdSimplex ℝ (Fin n)) :=
    (isCompact_univ_pi fun _ => hK).prod (IsCompact.of_isClosed_subset isCompact_Icc
      (isClosed_stdSimplex ℝ (Fin n)) (stdSimplex_subset_Icc ℝ))
  have himage : convexHull ℝ K =
      Φ '' ((Set.univ.pi fun _ : Fin n => K) ×ˢ stdSimplex ℝ (Fin n)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, w, hp, hw, hpx⟩ := exists_fin_combination hk0 hx
      exact ⟨(p, w), ⟨fun j _ => hp j, hw⟩, hpx⟩
    · rintro ⟨⟨p, w⟩, ⟨hp, hw⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun j _ => hw.1 j) hw.2
        fun j _ => subset_convexHull ℝ K (hp j (Set.mem_univ j))
  rw [himage]
  exact hD.image hΦ

/-- Every continuous linear functional on the dual of a finite-dimensional Hausdorff vector space
is evaluation at a vector. -/
theorem exists_eq_eval [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] (Φ : StrongDual ℝ (StrongDual ℝ E)) :
    ∃ T : E, ∀ w : StrongDual ℝ E, Φ w = w T := by
  let ψ : Module.Dual ℝ (Module.Dual ℝ E) :=
    Φ.toLinearMap ∘ₗ (LinearMap.toContinuousLinearMap :
      (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap
  refine ⟨(Module.evalEquiv ℝ E).symm ψ, fun w => ?_⟩
  have h := LinearMap.congr_fun ((Module.evalEquiv ℝ E).apply_symm_apply ψ) (w : E →ₗ[ℝ] ℝ)
  rw [Module.evalEquiv_apply, Module.Dual.eval_apply] at h
  have h3 : LinearMap.toContinuousLinearMap (w : E →ₗ[ℝ] ℝ) = w :=
    ContinuousLinearMap.ext fun v => by simp
  calc Φ w = Φ (LinearMap.toContinuousLinearMap (w : E →ₗ[ℝ] ℝ)) := by rw [h3]
    _ = ψ (w : E →ₗ[ℝ] ℝ) := rfl
    _ = (w : E →ₗ[ℝ] ℝ) ((Module.evalEquiv ℝ E).symm ψ) := h.symm
    _ = w ((Module.evalEquiv ℝ E).symm ψ) := rfl

end Hull

/-- Separation in the dual of a finite-dimensional Hausdorff vector space by evaluation at a
vector. Stated for any vector topology on `E`, so that a caller's sets in `StrongDual ℝ E` keep
the topology instance their own goals carry (for `E = L(X)` the operator-norm topology and the
strong topology are equal, but unfolding one into the other is expensive). -/
theorem exists_separating_eval {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {A : Set (StrongDual ℝ E)} (hA : Convex ℝ A) (hc : IsClosed A) {u : StrongDual ℝ E}
    (hu : u ∉ A) : ∃ (T : E) (s : ℝ), (∀ a ∈ A, a T < s) ∧ s < u T := by
  obtain ⟨Φ, s, h1, h2⟩ := geometric_hahn_banach_closed_point hA hc hu
  obtain ⟨T, hT⟩ := exists_eq_eval Φ
  exact ⟨T, s, fun a ha => hT a ▸ h1 a ha, hT u ▸ h2⟩

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
