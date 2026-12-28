/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Assembly
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Invariant
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Key
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Projection
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Step6
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Step7

/-! KLMM Problem 10.5 in finite dimensions, assembled from the library modules.

* Invariant: an `Iso(X)`-invariant inner product `Q`, for which every `S ∈ Z(X)` is skew.
* Key (Steps 2 and 3): an operator `S ∈ Z(X)` of top frequency `ω` and the key lemma.
* Projection (Step 4): the contractive maps `P` and `P ± ε S (1 - P)`.
* Frame (Step 5): the nonzero top vector from Key allows us to scale `Q` and choose a normal
  vector `y` in the top space.
* Step6 and Step7: for this `y` and `h = Q y`, the hypothesis `n'(X) = 1` gives `F_h = {y}`
  and `F*_y = {h}`.
* Assembly (Step 8): the norm comes from `Q`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- KLMM Problem 10.5 in finite dimensions: a nonzero finite-dimensional real normed space with
`n(X) = 0` and `n'(X) = 1` has a norm that comes from an inner product. -/
theorem normFromInnerProduct_of_numericalIndex_eq_zero [FiniteDimensional ℝ X] [Nontrivial X]
    (h0 : numericalIndex X = 0) (h1 : secondNumericalIndex X = 1) :
    NormFromInnerProduct X := by
  obtain ⟨Q, hsymm, hpos, hinv⟩ := exists_invariant_form (X := X)
  have hskew : ∀ S ∈ skewHermitian X, ∀ x y, Q (S x) y = -Q x (S y) :=
    fun S hS x y => form_skew_of_invariant hinv hS x y
  let P : PosForm X := ⟨Q, hsymm, hpos⟩
  obtain ⟨S, hS, ω, hω, hb, ⟨x0, hx0, hx0W⟩, hkey⟩ := exists_top_frequency P hskew
    (exists_ne_zero_mem_skewHermitian (numericalIndex_eq_zero_iff.mp h0))
  obtain ⟨Pr, ε, hε, hPt, hPo, hPn, hPa, hPs⟩ :=
    exists_projection_bound P hS (hskew S hS) hω hb
  let F : Frame X :=
    { Q := Q, symm := hsymm, pos := hpos, inv := hinv, skew := hskew, S := S, hS := hS, ω := ω,
      hω := hω, bound := hb, key := hkey, Pr := Pr, ε := ε, hε := hε, pr_top := hPt,
      pr_orth := hPo, pr_norm := hPn, pr_add := hPa, pr_sub := hPs }
  obtain ⟨c, hc, y, hy⟩ := F.exists_isNormal ⟨x0, hx0, hx0W⟩
  exact normFromInnerProduct_of_faces h1 (F.scale c hc).symm (F.scale c hc).nonneg
    (F.scale c hc).inv hy.norm.le (Frame.norm_Q_le hy hy.one hy.top) hy.one
    (fun z hz hz1 => Frame.eq_of_Q_eq_one h1 (F.scale c hc) hy hz hz1)
    (fun f hf hf1 => Frame.eq_of_apply_eq_one h1 hy hf hf1)

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
