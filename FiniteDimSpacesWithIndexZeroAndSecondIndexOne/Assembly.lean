/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.CriticalValue
public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.EuclideanBall

/-! Final assembly of the finite-dimensional proof from the normal vector of Steps 5 to 7.

Let `Q` be a symmetric positive semidefinite form invariant under `Iso(X)`, and `y` a vector
with `‖y‖ ≤ 1`, `‖h‖ ≤ 1` and `h y = 1` for `h = Q y ·`, whose faces are points:
`F_h = {z ∈ B : h z = 1} = {y}` and `F*_y = {f ∈ B* : f y = 1} = {h}`. Then `y` and `h` are
extreme, and when `n'(X) = 1` claim (A) puts every extreme point of `B` in `±Iso · y` and every
extreme point of `B*` in `±(Q (Iso · y) ·)`, both on the unit sphere of `Q`; the norm is then
`‖z‖ ^ 2 = Q z z` (EuclideanBall). -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A point of `A` that is the only point of `A` where a linear functional bounded by `1` on `A`
takes the value `1` is extreme in `A`. -/
theorem mem_extremePoints_of_exposed {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Set V}
    (φ : V →ₗ[ℝ] ℝ) (hφ : ∀ a ∈ A, φ a ≤ 1) {y : V} (hy : y ∈ A) (h1 : φ y = 1)
    (huniq : ∀ a ∈ A, φ a = 1 → a = y) : y ∈ A.extremePoints ℝ := by
  refine ⟨hy, fun a ha b hb hab => ?_⟩
  obtain ⟨s, t, hs, ht, hst, he⟩ := hab
  have e : s * φ a + t * φ b = 1 := by
    rw [← h1, ← he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hb1 := mul_le_mul_of_nonneg_left (hφ b hb) ht.le
  have ha1 : φ a = 1 := by
    refine le_antisymm (hφ a ha) ?_
    by_contra hlt
    push_neg at hlt
    have := mul_lt_mul_of_pos_left hlt hs
    linarith
  exact huniq a ha ha1

theorem surjective_of_mem_isometries [FiniteDimensional ℝ X] {g : X →L[ℝ] X}
    (hg : g ∈ isometries X) : Function.Surjective g := by
  have hinj : Function.Injective g := fun a b h => by
    have e : ‖a - b‖ = 0 := by rw [← hg (a - b), map_sub, h, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp e)
  exact (LinearMap.injective_iff_surjective (f := (g : X →ₗ[ℝ] X))).mp hinj

/-- **Step 8.** The norm comes from an inner product once Steps 5 to 7 supply `y`. -/
theorem normFromInnerProduct_of_faces [FiniteDimensional ℝ X] [Nontrivial X]
    (hv : secondNumericalIndex X = 1) {Q : X →L[ℝ] X →L[ℝ] ℝ} (hsymm : ∀ x y, Q x y = Q y x)
    (hpos : ∀ x, 0 ≤ Q x x) (hinv : ∀ g ∈ isometries X, ∀ x y, Q (g x) (g y) = Q x y)
    {y : X} (hy : ‖y‖ ≤ 1) (hQ : ‖Q y‖ ≤ 1) (hQy : Q y y = 1)
    (hF : ∀ z : X, ‖z‖ ≤ 1 → Q y z = 1 → z = y)
    (hF' : ∀ f : StrongDual ℝ X, ‖f‖ ≤ 1 → f y = 1 → f = Q y) : NormFromInnerProduct X := by
  have hyE : y ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    refine mem_extremePoints_of_exposed (Q y : X →L[ℝ] ℝ).toLinearMap (fun a ha => ?_)
      (mem_closedBall_zero_iff.mpr hy) hQy fun a ha h1 => hF a (mem_closedBall_zero_iff.mp ha) h1
    calc Q y a ≤ |Q y a| := le_abs_self _
      _ = ‖Q y a‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖Q y‖ * ‖a‖ := (Q y).le_opNorm a
      _ ≤ 1 * 1 := mul_le_mul hQ (mem_closedBall_zero_iff.mp ha) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hhE : Q y ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
    refine mem_extremePoints_of_exposed (ContinuousLinearMap.apply ℝ ℝ y).toLinearMap
      (fun f hf => ?_) (mem_closedBall_zero_iff.mpr hQ) hQy
      fun f hf h1 => hF' f (mem_closedBall_zero_iff.mp hf) h1
    show f y ≤ 1
    calc f y ≤ |f y| := le_abs_self _
      _ = ‖f y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
      _ ≤ 1 * 1 := mul_le_mul (mem_closedBall_zero_iff.mp hf) hy (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine normFromInnerProduct_of_form hsymm
    (sq_norm_eq_form_of_extremePoints hsymm hpos (fun x hx => ?_) (fun f hf => ?_))
  · obtain ⟨g, hg, hgx⟩ := exists_mem_isometries_apply_eq_one_or hv hx hhE
    have hgxB : ‖g x‖ ≤ 1 := by rw [hg]; exact mem_closedBall_zero_iff.mp hx.1
    rw [← hinv g hg x x]
    rcases hgx with h1 | h1
    · rw [hF (g x) hgxB h1, hQy]
    · have e : -g x = y := hF (-g x) (by rwa [norm_neg]) (by rw [map_neg, h1, neg_neg])
      rw [← neg_neg (g x), e]
      simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg, hQy]
  · obtain ⟨g, hg, hfg⟩ := exists_mem_isometries_apply_eq_one_or hv hyE hf
    have hsurj := surjective_of_mem_isometries hg
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf.1
    have hcomp : ∀ k : StrongDual ℝ X, ‖k‖ ≤ 1 → ‖k.comp g‖ ≤ 1 := fun k hk =>
      (k.opNorm_comp_le g).trans (by
        nlinarith [norm_le_one_of_mem_isometries hg, norm_nonneg k, norm_nonneg g])
    rcases hfg with h1 | h1
    · have e := hF' (f.comp g) (hcomp f hf1) h1
      refine ⟨g y, by rw [hinv g hg, hQy], fun z => ?_⟩
      obtain ⟨z', rfl⟩ := hsurj z
      rw [hinv g hg, ← e, ContinuousLinearMap.comp_apply]
    · have e := hF' ((-f).comp g) (hcomp (-f) (by rwa [norm_neg]))
        (by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, h1, neg_neg])
      refine ⟨-g y, by
        simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg]
        rw [hinv g hg, hQy], fun z => ?_⟩
      obtain ⟨z', rfl⟩ := hsurj z
      rw [map_neg, ContinuousLinearMap.neg_apply, hinv g hg, ← e, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.neg_apply, neg_neg]

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
