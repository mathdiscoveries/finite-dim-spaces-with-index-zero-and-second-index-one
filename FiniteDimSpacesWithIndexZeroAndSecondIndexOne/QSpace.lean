/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FiniteDimSpacesWithIndexZeroAndSecondIndexOne.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! The auxiliary invariant inner product on `X`, packaged as an inner product space.

Steps 2 to 7 use an inner product `⟨·,·⟩` on `X` beside its norm. A positive definite symmetric
form `Q` on `X` is bundled as `PosForm X`, and `QSpace P` is a copy of the vector space `X`
carrying the inner product `Q` and its own norm, so that Mathlib's spectral theory applies to
operators of `X` that are symmetric or skew for `Q`. The copy is a `def`, so the norm of `X`
never meets the norm of `Q`. -/

@[expose] public section

namespace FiniteDimSpacesWithIndexZeroAndSecondIndexOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (X) in
/-- A symmetric positive definite continuous bilinear form on `X`. -/
structure PosForm where
  /-- The form. -/
  Q : X →L[ℝ] X →L[ℝ] ℝ
  symm : ∀ x y, Q x y = Q y x
  pos : ∀ x, x ≠ 0 → 0 < Q x x

/-- The vector space `X` with the inner product of `P`. -/
@[nolint unusedArguments]
def QSpace (_P : PosForm X) : Type _ := X

namespace QSpace

variable (P : PosForm X)

instance : AddCommGroup (QSpace P) := inferInstanceAs (AddCommGroup X)

instance : Module ℝ (QSpace P) := inferInstanceAs (Module ℝ X)

/-- The identity of `X`, read into the copy. -/
def equiv : X ≃ₗ[ℝ] QSpace P := LinearEquiv.refl ℝ X

/-- The inner product of `P`. -/
noncomputable instance core : InnerProductSpace.Core ℝ (QSpace P) where
  inner x y := P.Q ((equiv P).symm x) ((equiv P).symm y)
  conj_inner_symm x y := by
    rw [conj_trivial]
    exact P.symm _ _
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    rcases eq_or_ne ((equiv P).symm x) 0 with h | h
    · simp [h]
    · exact (P.pos _ h).le
  add_left x y z := by
    rw [map_add, map_add, ContinuousLinearMap.add_apply]
  smul_left x y r := by
    rw [conj_trivial, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  definite x hx := by
    by_contra h
    have h' : (equiv P).symm x ≠ 0 := fun e => h ((equiv P).symm.injective (e.trans
      (map_zero _).symm))
    exact (P.pos _ h').ne' hx

noncomputable instance : NormedAddCommGroup (QSpace P) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core P)

noncomputable instance : InnerProductSpace ℝ (QSpace P) :=
  InnerProductSpace.ofCore (core P).toCore

instance [FiniteDimensional ℝ X] : FiniteDimensional ℝ (QSpace P) :=
  LinearEquiv.finiteDimensional (equiv P)

theorem inner_equiv (x y : X) :
    inner ℝ (equiv P x) (equiv P y) = P.Q x y := rfl

/-- An operator of `X`, acting on the copy. -/
def lin (T : X →L[ℝ] X) : QSpace P →ₗ[ℝ] QSpace P :=
  (equiv P).toLinearMap ∘ₗ (T : X →ₗ[ℝ] X) ∘ₗ (equiv P).symm.toLinearMap

theorem lin_equiv (T : X →L[ℝ] X) (x : X) : lin P T (equiv P x) = equiv P (T x) := rfl

theorem lin_mul (S T : X →L[ℝ] X) : lin P (S * T) = lin P S * lin P T := rfl

/-- For two operators `S` and `T` skew for `Q`, the sum `S T + T S` is symmetric on the copy. -/
theorem isSymmetric_lin_mul_of_skew {S T : X →L[ℝ] X}
    (hS : ∀ x y, P.Q (S x) y = -P.Q x (S y)) (hT : ∀ x y, P.Q (T x) y = -P.Q x (T y)) :
    (lin P S * lin P T + lin P T * lin P S).IsSymmetric := fun x y => by
  change P.Q (S (T ((equiv P).symm x)) + T (S ((equiv P).symm x))) ((equiv P).symm y) =
    P.Q ((equiv P).symm x) (S (T ((equiv P).symm y)) + T (S ((equiv P).symm y)))
  rw [map_add, ContinuousLinearMap.add_apply, map_add, hS, hT, hT, hS]
  ring

end QSpace

end FiniteDimSpacesWithIndexZeroAndSecondIndexOne
