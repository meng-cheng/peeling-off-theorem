import Mathlib.CategoryTheory.Monoidal.CommMon_
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor

/-!
# The negative factor in the category of local modules

Detect centralization of a free module by evaluating the double braiding on
its generators. This works in any hom universe. Apply it in the center to
the free module on the negative lift, over a positively lifted algebra.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.LocalMod TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v u

namespace PeelingOff

section Free

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {B : D} [MonObj B] [IsCommMonObj B] {V : D}

/-- It suffices that the underlying object centralize the free generators. -/
theorem free_centralizes (hV : Centralize V B) (N : LocalMod B) (hN : Centralize N.X V) :
    Centralize N (LocalMod.free B V hV) := by
  let M := LocalMod.free B V hV
  have := isIso_freeGen_whiskerRight_tensorπ V hV N
  have h₁ : tensorπ M N ≫ (β_ M N).hom.1 =
      (β_ M.X N.X).hom ≫ tensorπ N M := tensorπ_braiding _ _
  have h₂ : tensorπ N M ≫ (β_ N M).hom.1 =
      (β_ N.X M.X).hom ≫ tensorπ M N := tensorπ_braiding _ _
  apply Centralize.symm
  refine LocalMod.hom_ext ((cancel_epi (freeGen V hV ▷ N.X ≫ tensorπ M N)).mp ?_)
  rw [comp_val, id_val, Category.comp_id, Category.assoc, reassoc_of% h₁, h₂,
    reassoc_of% (doubleBraiding_naturality_left (freeGen V hV) N.X),
    reassoc_of% (centralize_iff.mp hN.symm)]

end Free

section Negative

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    (A : P) [MonObj A] [IsCommMonObj A] (V : P)

/-- The negative lift of V centralizes the positive lift of A, so free
induction gives a local module. -/
noncomputable def freeNegative : LocalMod ((ofBraided P).obj A) :=
  LocalMod.free _ ((ofReverseBraided P).obj V) (centralize_ofBraided_ofReverseBraided A V).symm

variable [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Ambient centralization descends to the free negative factor. -/
theorem centralizes_freeNegative (N : LocalMod ((ofBraided P).obj A))
    (hN : Centralize N.X ((ofReverseBraided P).obj V)) :
    Centralize N (freeNegative A V) :=
  free_centralizes (centralize_ofBraided_ofReverseBraided A V).symm N hN

end Negative

end PeelingOff
