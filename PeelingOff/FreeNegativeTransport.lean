import PeelingOff.SchauenburgBase
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra
import Canon.Lemmas.TensorCat.RightModBridge.Functor

/-!
# The negative crossing on free right modules

On free generators the Schauenburg half-braiding is the inverse crossing
in the ambient category. The induction tensorator sends the same generators
to the image of the tensorator of U. These two computations reduce the
compatibility in `PeelingOff.negative_transport` to braidedness of U.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.RightMod
open TensorCat.DrinfeldCenter Functor.LaxMonoidal
open scoped CategoryTheory.Obj

universe v v' u u'

namespace PeelingOff.Schauenburg

noncomputable section

variable {P : Type u} [Category.{v} P] [MonoidalCategory P]
    (A : P) [MonObj A]

variable {C : Type u'} [Category.{v'} C] (U : C ⥤ P)

/-- Induction along U with the tensorator for ordinary right modules. -/
abbrev freeInduction : C ⥤ RightMod A :=
  (RevBraided.toRev U ⋙ FreeMod.free (RevBraided.of A)) ⋙ freeFunctor A

private theorem unit_map {X Y : C} (g : X ⟶ Y) :
    FreeMod.unit A (U.obj X) ≫ ((freeInduction A U).map g).1 =
      U.map g ≫ FreeMod.unit A (U.obj Y) :=
  unit_whiskerRight_act (free A (U.obj Y)) (U.map g ≫ FreeMod.unit A (U.obj Y))

variable [BraidedCategory P] [IsCommMonObj A]

open scoped MonObj in
/-- Forgetting the central structure of a free negative module gives the
ordinary free right module on the same generator. -/
def freeNegativeIso (V : P) :
    (underlying A).obj (freeNegative A V) ≅ free A V := by
  refine RightMod.isoMk (Iso.refl _) ?_
  erw [Iso.refl_hom, Category.comp_id, id_whiskerRight, Category.id_comp]
  let X := (ofReverseBraided P).obj V
  let B := (ofBraided P).obj A
  change (forget P).map ((α_ X B B).hom ≫ X ◁ μ[B]) = _
  erw [Functor.map_comp, forget_map_associator_hom, forget_map_whiskerLeft, forget_mul]
  rfl

private theorem unit_half (V W : P) :
    (FreeMod.unit A V ⊗ₘ FreeMod.unit A W) ≫
      (halfBraiding (freeNegative A V).X (W ⊗ A)).hom =
    (β_ W V).inv ≫ (FreeMod.unit A W ⊗ₘ FreeMod.unit A V) := by
  have h := halfBraiding_comm
    (LocalMod.freeGen _ (centralize_ofBraided_ofReverseBraided A V).symm) W
  erw [LocalMod.freeGen, Functor.map_comp, forget_map_rightUnitor_inv, forget_map_whiskerLeft,
    forget_one] at h
  change FreeMod.unit A V ▷ W ≫ (halfBraiding (freeNegative A V).X W).hom =
    (β_ W V).inv ≫ W ◁ FreeMod.unit A V at h
  have h' := halfBraiding_naturality (freeNegative A V).X (FreeMod.unit A W)
  change (V ⊗ A) ◁ FreeMod.unit A W ≫ (halfBraiding (freeNegative A V).X (W ⊗ A)).hom =
    (halfBraiding (freeNegative A V).X W).hom ≫ FreeMod.unit A W ▷ (V ⊗ A) at h'
  erw [MonoidalCategory.tensorHom_def, Category.assoc, h', ← Category.assoc, h,
    Category.assoc, ← MonoidalCategory.tensorHom_def']
  rfl

variable [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

private theorem freeGen_cross (V W : P)
    (b : HalfBraiding ((underlying A).obj (freeNegative A V)))
    (hb : ∀ N : RightMod A, tensorπ ((underlying A).obj (freeNegative A V)) N ≫
        (b.β N).hom.1 = (halfBraiding (freeNegative A V).X N.X).hom ≫
          tensorπ N ((underlying A).obj (freeNegative A V))) :
    freeGen A V W ≫ ((freeNegativeIso A V).inv ▷ free A W).1 ≫ (b.β (free A W)).hom.1 ≫
      (free A W ◁ (freeNegativeIso A V).hom).1 = (β_ W V).inv ≫ freeGen A W V := by
  unfold freeGen
  erw [Category.assoc, reassoc_of% tensorπ_whiskerRight, reassoc_of% hb,
    Category.assoc, tensorπ_whiskerLeft]
  change (FreeMod.unit A V ⊗ₘ FreeMod.unit A W) ≫ 𝟙 (V ⊗ A) ▷ (W ⊗ A) ≫
      (halfBraiding (freeNegative A V).X (W ⊗ A)).hom ≫ (W ⊗ A) ◁ 𝟙 (V ⊗ A) ≫
        tensorπ (free A W) (free A V) = _
  erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp,
    ← Category.assoc, unit_half, Category.assoc]
  rfl

variable [MonoidalCategory C] [BraidedCategory C] [U.Braided]

private theorem freeGen_μ (X Y : C) :
    freeGen A (U.obj X) (U.obj Y) ≫ (μ (freeInduction A U) X Y).1 =
      μ U X Y ≫ FreeMod.unit A (U.obj (X ⊗ Y)) := by
  unfold freeInduction
  erw [comp_μ, comp_μ, FreeMod.free_μ, Category.id_comp, comp_val]
  change freeGen A (U.obj X) (U.obj Y) ≫ (freeTensorIso A (U.obj X) (U.obj Y)).hom.1 ≫ _ = _
  erw [reassoc_of% freeGen_freeTensorIso]
  exact unit_whiskerRight_act (free A (U.obj (X ⊗ Y)))
    (μ U X Y ≫ FreeMod.unit A (U.obj (X ⊗ Y)))

/-- The half-braiding of the negative local module on induced modules
is the inverse crossing of C, conjugated by the induction tensorators. -/
theorem freeNegative_transport (X : C)
    (b : HalfBraiding ((underlying A).obj (freeNegative A (U.obj X))))
    (hb : ∀ N : RightMod A, tensorπ ((underlying A).obj (freeNegative A (U.obj X))) N ≫
        (b.β N).hom.1 = (halfBraiding (freeNegative A (U.obj X)).X N.X).hom ≫
          tensorπ N ((underlying A).obj (freeNegative A (U.obj X)))) (Y : C) :
    (b.β ((freeInduction A U).obj Y)).hom ≫
        (freeInduction A U).obj Y ◁ (freeNegativeIso A (U.obj X)).hom ≫
          μ (freeInduction A U) Y X =
      (freeNegativeIso A (U.obj X)).hom ▷ (freeInduction A U).obj Y ≫
        μ (freeInduction A U) X Y ≫ (freeInduction A U).map (β_ Y X).inv := by
  apply (cancel_epi ((freeNegativeIso A (U.obj X)).inv ▷ (freeInduction A U).obj Y)).mp
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  refine freeTensor_hom_ext (V := U.obj X) (W := U.obj Y) ?_
  simp only [comp_val]
  erw [reassoc_of% freeGen_cross A (U.obj X) (U.obj Y) b hb, freeGen_μ,
    comp_val, ← Category.assoc (freeGen A _ _), freeGen_μ, Category.assoc, unit_map]
  have h : μ U X Y ≫ U.map (β_ Y X).inv =
      (β_ (U.obj Y) (U.obj X)).inv ≫ μ U Y X :=
    RevBraided.μ_toRev_comp_map_braiding_inv U X Y
  erw [← Category.assoc (μ U X Y), h, Category.assoc]
  rfl

end
end PeelingOff.Schauenburg
