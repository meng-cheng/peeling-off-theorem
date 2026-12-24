import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Canon.TensorCat.LocalModule.Braided

/-!
# Transport of coequalizers for local module tensor products

The action maps for transported modules have new domains and codomains.
The tensorator and the algebra isomorphism identify their parallel pair
with the image of the original pair.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.LocalMod

namespace PeelingOff

/-- A preserved coequalizer remains a coequalizer after identifying the
objects of the parallel pair through two isomorphisms. -/
theorem transport_cofork {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [PreservesFiniteColimits F] {X Y Z : C} {f g : X ⟶ Y} {π : Y ⟶ Z}
    (h : f ≫ π = g ≫ π) (hc : IsColimit (Cofork.ofπ π h))
    {U V : D} {a b : U ⟶ V} (s : U ≅ F.obj X) (t : V ≅ F.obj Y)
    (ha : a ≫ t.hom = s.hom ≫ F.map f) (hb : b ≫ t.hom = s.hom ≫ F.map g) :
    ∃ w : a ≫ t.hom ≫ F.map π = b ≫ t.hom ≫ F.map π,
      Nonempty (IsColimit (Cofork.ofπ (t.hom ≫ F.map π) w)) := by
  have w : a ≫ t.hom ≫ F.map π = b ≫ t.hom ≫ F.map π := by
    rw [reassoc_of% ha, reassoc_of% hb, ← F.map_comp, h, F.map_comp]
  have hF := isColimitCoforkMapOfIsColimit F h hc
  refine ⟨w, ⟨Cofork.IsColimit.mk' _ fun c => ?_⟩⟩
  have hπ : F.map f ≫ t.inv ≫ c.π = F.map g ≫ t.inv ≫ c.π := by
    rw [← cancel_epi s.hom, ← Category.assoc, ← ha, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc s.hom, ← hb, Category.assoc, Iso.hom_inv_id_assoc, c.condition]
  let d := Cofork.IsColimit.desc' hF (t.inv ≫ c.π) hπ
  have hd : F.map π ≫ d.1 = t.inv ≫ c.π := d.2
  refine ⟨d.1, ?_, ?_⟩
  · rw [Cofork.π_ofπ, Category.assoc, hd, Iso.hom_inv_id_assoc]
  · intro m hm
    rw [Cofork.π_ofπ, Category.assoc] at hm
    apply Cofork.IsColimit.hom_ext hF
    change F.map π ≫ m = F.map π ≫ d.1
    rw [hd, ← hm, Iso.inv_hom_id_assoc]

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A]

/-- Balancedness with the two parallel arrows displayed explicitly. -/
theorem tensorπ_balanced (M N : LocalMod A) :
    M.act ▷ N.X ≫ tensorπ M N =
      ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) ≫ tensorπ M N :=
  (tensorπ_condition M N).trans (Category.assoc _ _ _).symm

/-- The relative tensor product projection exhibits this coequalizer. -/
noncomputable def tensorπ_colimit (M N : LocalMod A) :
    IsColimit (Cofork.ofπ (tensorπ M N) (tensorπ_balanced M N)) := by
  refine Cofork.IsColimit.mk' _ fun c => ?_
  have h := c.condition.trans (Category.assoc _ _ _)
  refine ⟨tensorDesc c.π h, tensorπ_desc c.π h, ?_⟩
  intro m hm
  rw [Cofork.π_ofπ] at hm
  rw [← cancel_epi (tensorπ M N), hm, tensorπ_desc]

end PeelingOff
