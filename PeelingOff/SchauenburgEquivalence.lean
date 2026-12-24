import PeelingOff.Schauenburg
import PeelingOff.SchauenburgDimension

/-!
# Schauenburg equivalence for a positive central lift

Full faithfulness suffices in the proof of peeling off. Separately, the
dimension formula proves that the very same functor is essentially
surjective, with no choice of an absorption equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v u

namespace PeelingOff.Schauenburg

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [IsFusion ℂ P]
    (A : P) [MonObj A] [IsCommMonObj A]

/-- For every condensable A, the explicit Schauenburg functor K is an
equivalence. The tensor products can use any compatible coequalizers. -/
theorem K_isEquivalence [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (hA : IsCondensable ℂ A) : (K A).IsEquivalence := by
  have := forget_preserves P
  have := RightMod.isFusion_of_isCondensable ℂ A hA
  have := centralLocalFusion hA
  have : IsFusion ℂ (DrinfeldCenter (RightMod A)) := isFusion_of_isFusion_of_charZero ℂ
  obtain ⟨kf, kfaith⟩ := K_full_faithful A hA
  have := essSurj_of_FPdimCat_le ℂ (K A) (dimension A hA).le
  exact {}

/-- The local modules in Z(P) for the positive lift of A are braided
tensor equivalent over ℂ to the center of the category of right A-modules. -/
theorem equivalence (hA : IsCondensable ℂ A) :
    haveI := IsMultitensor.hasCoequalizers ℂ P
    haveI : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft ℂ
    haveI : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight ℂ
    haveI : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
    haveI := IsMultitensor.hasCoequalizers ℂ (DrinfeldCenter P)
    haveI : ∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft ℂ
    haveI : ∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight ℂ
    IsBraidedEquivalent ℂ (Mods A) (DrinfeldCenter (RightMod A)) := by
  have := IsMultitensor.hasCoequalizers ℂ P
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  have := IsMultitensor.hasCoequalizers ℂ (DrinfeldCenter P)
  have : ∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  have := forget_preserves P
  have := K_isEquivalence A hA
  exact ⟨K A, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end PeelingOff.Schauenburg
