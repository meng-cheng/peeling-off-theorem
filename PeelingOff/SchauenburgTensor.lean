import PeelingOff.CoforkTransport
import PeelingOff.SchauenburgBase

/-!
# The tensorator of the Schauenburg comparison

Forgetting from Z(P) to P preserves the coequalizer defining the relative
tensor product. The two actions used by the coequalizer become precisely
those defining the tensor product of right modules, since A has the positive
half-braiding. The comparison map is fixed by its value on the projection.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.RightMod
open scoped CategoryTheory.Obj

universe v u

namespace PeelingOff.Schauenburg

noncomputable section

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    {A : P} [MonObj A] [IsCommMonObj A]
    [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Identify any coequalizer with the right-module tensor product, provided
that the right action comes from the second factor. -/
private theorem isoOfCofork {M N K : RightMod A} (m : M.X ⊗ N.X ⟶ K.X)
    (h : M.act ▷ N.X ≫ m = ((α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act)) ≫ m)
    (hc : IsColimit (Cofork.ofπ m h))
    (ha : m ▷ A ≫ K.act = (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ m) :
    ∃ e : M ⊗ N ≅ K, tensorπ M N ≫ e.hom.1 = m := by
  let f := tensorDesc (M := M) (N := N) m (h.trans (Category.assoc _ _ _))
  have hf : tensorπ M N ≫ f = m := tensorπ_desc _ _
  let d := Cofork.IsColimit.desc' hc (tensorπ M N)
    ((tensorπ_condition M N).trans (Category.assoc _ _ _).symm)
  have hd : m ≫ d.1 = tensorπ M N := d.2
  refine ⟨isoMk ⟨f, d.1, ?_, Cofork.IsColimit.hom_ext hc ?_⟩ ?_, hf⟩
  · rw [← cancel_epi (tensorπ M N), reassoc_of% hf, hd, Category.comp_id]
  · change m ≫ d.1 ≫ f = m ≫ 𝟙 _
    rw [reassoc_of% hd, hf, Category.comp_id]
  · have : Epi (tensorπ M N ▷ A) :=
      inferInstanceAs (Epi ((tensorRight A).map (coequalizer.π _ _)))
    change (M ⊗ N).act ≫ f = f ▷ A ≫ K.act
    rw [← cancel_epi (tensorπ M N ▷ A), tensorπ_act_assoc, hf, ← comp_whiskerRight_assoc, hf, ha]

variable [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

private def unitIso (A : P) [MonObj A] [IsCommMonObj A] :
    𝟙_ (RightMod A) ≅ (underlying A).obj (𝟙_ (Mods A)) :=
  RightMod.isoMk (Iso.refl A) (by
    change MonObj.mul (X := A) ≫ 𝟙 A =
      𝟙 A ▷ A ≫ (DrinfeldCenter.forget P).map (MonObj.mul (X := (DrinfeldCenter.ofBraided P).obj A))
    rw [forget_mul, id_whiskerRight]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable [PreservesFiniteColimits (DrinfeldCenter.forget P)]

private theorem existsTensorIso (M N : Mods A) :
    ∃ e : (underlying A).obj M ⊗ (underlying A).obj N ≅ (underlying A).obj (M ⊗ N),
      tensorπ ((underlying A).obj M) ((underlying A).obj N) ≫ e.hom.1 =
        (DrinfeldCenter.forget P).map (LocalMod.tensorπ M N) := by
  let U := DrinfeldCenter.forget P
  let h := isColimitCoforkMapOfIsColimit U (tensorπ_balanced M N) (tensorπ_colimit M N)
  refine isoOfCofork (M := (underlying A).obj M) (N := (underlying A).obj N)
    (K := (underlying A).obj (M ⊗ N)) _ ?_ h ?_
  · exact (U.map_comp _ _).symm.trans ((congrArg U.map (tensorπ_balanced M N)).trans (U.map_comp _ _))
  · exact congrArg U.map (LocalMod.tensorπ_act M N)

private def tensorIso (M N : Mods A) := (existsTensorIso M N).choose

@[reassoc]
private theorem tensorπ_iso (M N : Mods A) :
    tensorπ ((underlying A).obj M) ((underlying A).obj N) ≫ (tensorIso M N).hom.1 =
      (DrinfeldCenter.forget P).map (LocalMod.tensorπ M N) :=
  (existsTensorIso M N).choose_spec

/-- Compare the tensor products after forgetting the central structure. -/
def underlyingCore (A : P) [MonObj A] [IsCommMonObj A] : (underlying A).CoreMonoidal where
  εIso := unitIso A
  μIso := tensorIso
  μIso_hom_natural_left {M N} f V := by
    refine RightMod.hom_ext ((cancel_epi (tensorπ ((underlying A).obj M) ((underlying A).obj V))).mp ?_)
    simp only [comp_val]
    rw [reassoc_of% (tensorπ_whiskerRight ((underlying A).map f) _),
      tensorπ_iso, tensorπ_iso_assoc]
    exact congrArg (DrinfeldCenter.forget P).map (LocalMod.tensorπ_whiskerRight f V).symm
  μIso_hom_natural_right {M N} V f := by
    refine RightMod.hom_ext ((cancel_epi (tensorπ ((underlying A).obj V) ((underlying A).obj M))).mp ?_)
    simp only [comp_val]
    rw [reassoc_of% (tensorπ_whiskerLeft _ ((underlying A).map f)),
      tensorπ_iso, tensorπ_iso_assoc]
    exact congrArg (DrinfeldCenter.forget P).map (LocalMod.tensorπ_whiskerLeft V f).symm
  associativity X Y Z := by
    let U := underlying A
    have : Epi (tensorπ (U.obj X) (U.obj Y) ▷ (U.obj Z).X) :=
      inferInstanceAs (Epi ((tensorRight (U.obj Z).X).map (coequalizer.π _ _)))
    refine RightMod.hom_ext ((cancel_epi (tensorπ (U.obj X ⊗ U.obj Y) (U.obj Z))).mp
      ((cancel_epi (tensorπ (U.obj X) (U.obj Y) ▷ (U.obj Z).X)).mp ?_))
    simp only [comp_val]
    rw [tensorπ_associator_assoc, reassoc_of% (tensorπ_whiskerRight _ _),
      ← comp_whiskerRight_assoc, tensorπ_iso, tensorπ_iso_assoc,
      reassoc_of% (tensorπ_whiskerLeft _ _), ← whiskerLeft_comp_assoc, tensorπ_iso, tensorπ_iso]
    exact congrArg (DrinfeldCenter.forget P).map (LocalMod.tensorπ_associator X Y Z)
  left_unitality X := by
    refine RightMod.hom_ext ((cancel_epi (tensorπ (𝟙_ (RightMod A)) ((underlying A).obj X))).mp ?_)
    simp only [comp_val]
    rw [tensorπ_leftUnitor, reassoc_of% (tensorπ_whiskerRight _ _), tensorπ_iso_assoc]
    have h : (unitIso A).hom.1 = 𝟙 A := rfl
    erw [h, id_whiskerRight, Category.id_comp]
    exact congrArg (DrinfeldCenter.forget P).map (LocalMod.tensorπ_leftUnitor X).symm
  right_unitality X := by
    refine RightMod.hom_ext ((cancel_epi (tensorπ ((underlying A).obj X) (𝟙_ (RightMod A)))).mp ?_)
    simp only [comp_val]
    rw [tensorπ_rightUnitor, reassoc_of% (tensorπ_whiskerLeft _ _), tensorπ_iso_assoc]
    have h : (unitIso A).hom.1 = 𝟙 A := rfl
    erw [h, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact congrArg (DrinfeldCenter.forget P).map (LocalMod.tensorπ_rightUnitor X).symm

instance underlying_monoidal (A : P) [MonObj A] [IsCommMonObj A] : (underlying A).Monoidal :=
  (underlyingCore A).toMonoidal

@[reassoc]
theorem tensorπ_μ (M N : Mods A) :
    tensorπ ((underlying A).obj M) ((underlying A).obj N) ≫
      (Functor.LaxMonoidal.μ (underlying A) M N).1 =
      (DrinfeldCenter.forget P).map (LocalMod.tensorπ M N) :=
  tensorπ_iso M N

theorem ε_val (A : P) [MonObj A] [IsCommMonObj A] :
    (Functor.LaxMonoidal.ε (underlying A)).1 = 𝟙 A := rfl

end
end PeelingOff.Schauenburg
