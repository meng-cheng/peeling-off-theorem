import PeelingOff.SchauenburgMonoidal
import PeelingOff.SchauenburgLinear
import PeelingOff.ComparisonFull
import PeelingOff.FreeNegativeTransport
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence

/-!
# The Schauenburg comparison for the positive lift

K sends a central local module to its underlying right module with the
descended half-braiding. If induction along U is an equivalence, transport
through the inverse identifies the free negative modules with the negative
copy of the source of U.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v w u u'

namespace PeelingOff.Schauenburg

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [IsFusion ℂ P]
    (A : P) [MonObj A] [IsCommMonObj A]

section Comparison

variable [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The additive forgetful functor preserves finite colimits because its
source is semisimple. -/
theorem forget_preserves (P : Type u) [Category.{v} P] [Preadditive P] [Linear ℂ P]
    [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [IsFusion ℂ P] :
    PreservesFiniteColimits (forget P) := by
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  let := IsLocallyFinite.toAbelian ℂ P
  exact preservesFiniteColimits_of_isSemisimple ℂ (forget P)

/-- Full faithfulness holds for any condensable algebra in a braided fusion
category, including a degenerate one. -/
theorem K_full_faithful (hA : IsCondensable ℂ A) : (K A).Full ∧ (K A).Faithful := by
  have := forget_preserves P
  have := RightMod.isFusion_of_isCondensable ℂ A hA
  exact comparison_full_faithful A hA (K A)

end Comparison

variable {C : Type u'} [Category.{w} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (U : C ⥤ P) [U.Braided]

set_option backward.isDefEq.respectTransparency false in
/-- The free negative objects go to the reverse-braided embedding of C.
Only full faithfulness of K is needed for this comparison. -/
theorem hasNegativeComparison (hA : IsCondensable ℂ A)
    [(freeInduction A U).IsEquivalence] [(freeInduction A U).Additive]
    [(freeInduction A U).Linear ℂ] : HasNegativeComparison A U := by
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
  obtain ⟨kf, kfaith⟩ := K_full_faithful A hA
  let e := (freeInduction A U).asEquivalence
  let : e.functor.Monoidal := show (freeInduction A U).Monoidal from inferInstance
  let := e.inverseMonoidal
  have : e.IsMonoidal := inferInstance
  have : e.functor.Additive := inferInstanceAs (freeInduction A U).Additive
  have : e.functor.Linear ℂ := inferInstanceAs ((freeInduction A U).Linear ℂ)
  have : (push e).IsEquivalence := CenterTransport.centerFunctor_isEquivalence e.symm
  refine ⟨K A ⋙ push e, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  intro X
  exact negative_transport e X ((K A).obj (freeNegative A (U.obj X)))
    (freeNegativeIso A (U.obj X))
    (freeNegative_transport A U X (moduleHalf A (freeNegative A (U.obj X)))
      (tensorπ_moduleHalf A _))

end PeelingOff.Schauenburg
