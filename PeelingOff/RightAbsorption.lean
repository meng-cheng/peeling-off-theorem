import PeelingOff.Absorption
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence

/-!
# Absorption with right modules

Canon's `RightMod` uses the crossing from A ⊗ W to W ⊗ A, whereas the
Kleisli tensor product in `FreeMod` uses the inverse crossing. We use
`FreeMod` for the reversed braiding to obtain the right tensorator. Only
the underlying equivalence of categories is transported from absorption.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory TensorCat

universe v u₁ u₂ u₃

namespace PeelingOff

/-- Replace a fully faithful embedding of free objects in their completion
by a different fully faithful realization in which they generate by retracts. -/
private theorem change_completion {C D E R : Type*}
    [Category* C] [Category* D] [Category* E] [Category* R] [IsIdempotentComplete C]
    (F : C ⥤ D) (G : D ⥤ E) (H : D ⥤ R)
    [G.Full] [G.Faithful] [H.Full] [H.Faithful]
    (he : (F ⋙ G).IsEquivalence)
    (hr : ∀ Y : R, ∃ X, Nonempty (Retract Y (H.obj X))) :
    (F ⋙ H).IsEquivalence := by
  have := Functor.Full.of_comp_faithful F G
  have := Functor.Faithful.of_comp F G
  have := Functor.essSurj_of_comp_fully_faithful F G
  have := isStableUnderRetracts_essImage (F ⋙ H)
  have : (F ⋙ H).EssSurj := by
    constructor
    intro Y
    obtain ⟨X, ⟨r⟩⟩ := hr Y
    exact (F ⋙ H).essImage.prop_of_retract r
      ⟨F.objPreimage X, ⟨H.mapIso (F.objObjPreimageIso X)⟩⟩
  exact {}

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ]
    (T : RevBraided B × C ⥤ P) [T.Monoidal]
    [hT : Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)]

/-- The actual free right module functor on the copy of C in the second factor. -/
noncomputable abbrev rightInduction : C ⥤ RightMod (canonicalAlgebra (𝟭 B) j T) :=
  (RevBraided.toRev (sndFunctor T) ⋙
    FreeMod.free (RevBraided.of (canonicalAlgebra (𝟭 B) j T))) ⋙
      RightMod.freeFunctor (canonicalAlgebra (𝟭 B) j T)

omit [BraidedCategory P] [Fact (IsProdBraided T)] in
/-- On objects the forward functor is exactly X ↦ (1 ⊠ X) ⊗ A. -/
theorem rightInduction_obj (X : C) :
    (rightInduction j T).obj X =
      RightMod.free (canonicalAlgebra (𝟭 B) j T) ((sndFunctor T).obj X) := rfl

variable [IsFusion ℂ C] [MonoidalLinear ℂ P] [IsFusion ℂ P] [j.Full]

/-- The explicit free right module functor is an equivalence of categories. -/
theorem rightAbsorption : (rightInduction j T).IsEquivalence := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := ℂ)
  let A := canonicalAlgebra (𝟭 B) j T
  let F := RevBraided.toRev (sndFunctor T) ⋙ FreeMod.free (RevBraided.of A)
  refine change_completion F (toKaroubi (FreeMod (RevBraided.of A)))
    (RightMod.freeFunctor A) (absorption j T) ?_
  intro M
  obtain ⟨i, p, h⟩ := RightMod.exists_retract_free
    (canonicalAlgebra.isSeparableAlgebra (𝟭 B) j T) M
  exact ⟨FreeMod.of (RevBraided.of M.X), ⟨⟨i, p, h⟩⟩⟩

/-- The chosen equivalence to use for transport through the center. -/
noncomputable def rightAbsorptionEquivalence :
    C ≌ RightMod (canonicalAlgebra (𝟭 B) j T) := by
  have := rightAbsorption j T
  exact (rightInduction j T).asEquivalence

set_option backward.isDefEq.respectTransparency false in
/-- Equip the inverse by adjunction to the specified tensor functor. -/
theorem rightAbsorption_isMonoidal [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    let E := rightAbsorptionEquivalence j T
    letI : E.functor.Monoidal := show (rightInduction j T).Monoidal from inferInstance
    letI := E.inverseMonoidal
    E.IsMonoidal := inferInstance

/-- Tensoriality for any compatible choices of coequalizers. -/
theorem rightAbsorption_tensor_of_colimits [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    IsTensorFunctor ℂ (rightInduction j T) := by
  have := hT.out.additive_sndFunctor
  have : (RevBraided.toRev (sndFunctor T)).Linear ℂ := hT.out.linear_sndFunctor
  have : (FreeMod.free (RevBraided.of (canonicalAlgebra (𝟭 B) j T))).Linear ℂ :=
    { map_smul := fun f c => FreeMod.inc_smul ℂ c f }
  have := rightAbsorption j T
  exact IsTensorFunctor.of_isEquivalence (rightInduction j T)

/-- The explicit linear tensor equivalence, with its forward functor fixed.
The coequalizers and preservation facts are supplied by fusion. -/
theorem rightAbsorption_tensor :
    haveI := IsMultitensor.hasCoequalizers ℂ P
    haveI : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft ℂ
    haveI : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight ℂ
    IsTensorFunctor ℂ (rightInduction j T) ∧ (rightInduction j T).IsEquivalence := by
  have := IsMultitensor.hasCoequalizers ℂ P
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  exact ⟨rightAbsorption_tensor_of_colimits j T, rightAbsorption j T⟩

end PeelingOff
