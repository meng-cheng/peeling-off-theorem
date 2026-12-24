import PeelingOff.Balance
import PeelingOff.CoforkTransport
import PeelingOff.LocalAction

/-!
# Braided tensor structure of the local lift

After forgetting, the tensor comparison is the tensorator of F followed
by the image of the relative tensor projection. The two balance identities
and preservation of coequalizers allow the use of Canon's universal property.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.Monoidal LocalMod
open scoped CategoryTheory.Obj

universe v w u u'

namespace PeelingOff

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u'} [Category.{w} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {A : C} [MonObj A] [IsCommMonObj A]
    {B : D} [MonObj B] [IsCommMonObj B] (i : F.obj A ≅ B) [IsMonHom i.hom]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [PreservesFiniteColimits F]

omit [IsCommMonObj B] in
open LocalTransport in
/-- The transported projection is a coequalizer for the transported actions. -/
theorem localLift_coequalizer (M N : LocalMod A) :
    let X := (localLift F i).obj M
    let Y := (localLift F i).obj N
    let p := μ F M.X N.X ≫ F.map (tensorπ M N)
    ∃ h : X.act ▷ Y.X ≫ p =
        ((α_ X.X B Y.X).hom ≫ X.X ◁ ((β_ B Y.X).hom ≫ Y.act)) ≫ p,
      Nonempty (IsColimit (Cofork.ofπ p h)) :=
  transport_cofork F (tensorπ_balanced M N) (tensorπ_colimit M N)
    (triple F i M.X N.X) (μIso F M.X N.X)
    (first_leg F i M.X N.X M.act) (second_leg F i M.X N.X N.act)

variable [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Canon's universal property determines the lifted braiding and tensorator. -/
theorem localLift_exists_braided :
    ∃ b : (localLift F i).Braided,
      @Functor.LaxMonoidal.comp (LocalMod A) _ _ (LocalMod B) _ _ D _ _
        (localLift F i) (LocalMod.forget B) b.toLaxMonoidal inferInstance =
        (inferInstance : (LocalMod.forget A ⋙ F).LaxMonoidal) := by
  let _ : (LocalMod.forget A).LaxBraided :=
    { braided := fun M N => tensorπ_braiding M N }
  let h : (localLift F i ⋙ LocalMod.forget B).LaxBraided :=
    inferInstanceAs (LocalMod.forget A ⋙ F).LaxBraided
  choose hc hu using localLift_coequalizer F i
  exact (existsUnique_braided_comp_forget (localLift F i) h (localLiftUnit F i)
    (IsMonHom.one_hom i.inv) hc hu).exists

instance localLift_braided : (localLift F i).Braided :=
  (localLift_exists_braided F i).choose

/-- The unit comparison is the module map induced by the inverse
algebra isomorphism. -/
theorem localLift_unit :
    ε (localLift F i) = (localLiftUnit F i).hom := by
  apply LocalMod.hom_ext_unit (A := B) (N := (localLift F i).obj (LocalMod.unit A))
  exact (congrArg (fun m => @Functor.LaxMonoidal.ε _ _ _ _ _ _ _ m)
    (localLift_exists_braided F i).choose_spec).trans (IsMonHom.one_hom i.inv).symm

/-- The lifted tensorator agrees with the original one on underlying objects. -/
theorem localLift_tensorπ (M N : LocalMod A) :
    tensorπ ((localLift F i).obj M) ((localLift F i).obj N) ≫
      (μ (localLift F i) M N).1 = μ F M.X N.X ≫ F.map (tensorπ M N) :=
  congrArg (fun m => @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ m M N)
    (localLift_exists_braided F i).choose_spec

end
end PeelingOff
