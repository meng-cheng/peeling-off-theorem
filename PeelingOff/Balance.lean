import Canon.Lemmas.TensorCat.LocalModule.Universal

/-!
# Transporting the two maps that define the relative tensor product

The tensorator of F and the algebra isomorphism identify the parallel
pair on the lifted modules with the image of the original parallel pair.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.Monoidal

universe v w u u'

namespace PeelingOff.LocalTransport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u'} [Category.{w} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {A : C} {B : D} (i : F.obj A ≅ B)

/-- The identification on the common domain of the two maps. -/
noncomputable def triple (X Y : C) :
    (F.obj X ⊗ B) ⊗ F.obj Y ≅ F.obj ((X ⊗ A) ⊗ Y) :=
  ((whiskerLeftIso (F.obj X) i.symm ≪≫ μIso F X A) ⊗ᵢ Iso.refl (F.obj Y)) ≪≫
    μIso F (X ⊗ A) Y

theorem triple_hom (X Y : C) :
    (triple F i X Y).hom =
      (F.obj X ◁ i.inv) ▷ F.obj Y ≫ μ F X A ▷ F.obj Y ≫ μ F (X ⊗ A) Y := by
  simp only [triple, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    comp_whiskerRight, Category.assoc]
  rfl

/-- Compatibility with the right action on the first module. -/
theorem first_leg (X Y : C) (a : X ⊗ A ⟶ X) :
    (F.obj X ◁ i.inv ≫ μ F X A ≫ F.map a) ▷ F.obj Y ≫ μ F X Y =
      (triple F i X Y).hom ≫ F.map (a ▷ Y) := by
  rw [triple_hom, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, μ_natural_left, Category.assoc, Category.assoc]

/-- The transported right action gives the transported left action. -/
theorem left_action (Y : C) (a : Y ⊗ A ⟶ Y) :
    (β_ B (F.obj Y)).hom ≫ F.obj Y ◁ i.inv ≫ μ F Y A ≫ F.map a =
      i.inv ▷ F.obj Y ≫ μ F A Y ≫ F.map ((β_ A Y).hom ≫ a) := by
  rw [F.map_comp, ← BraidedCategory.braiding_naturality_left_assoc,
    Functor.LaxBraided.braided_assoc]

/-- Compatibility with the left action on the second module. -/
theorem second_leg (X Y : C) (a : Y ⊗ A ⟶ Y) :
    ((α_ (F.obj X) B (F.obj Y)).hom ≫
      F.obj X ◁ ((β_ B (F.obj Y)).hom ≫ F.obj Y ◁ i.inv ≫ μ F Y A ≫ F.map a)) ≫ μ F X Y =
    (triple F i X Y).hom ≫
      F.map ((α_ X A Y).hom ≫ X ◁ ((β_ A Y).hom ≫ a)) := by
  rw [left_action, triple_hom, F.map_comp (α_ X A Y).hom]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [μ_natural_right, Functor.LaxMonoidal.associativity_assoc,
    associator_naturality_middle_assoc, whiskerLeft_comp]

end PeelingOff.LocalTransport
