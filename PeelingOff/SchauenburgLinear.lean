import PeelingOff.SchauenburgHalf
import PeelingOff.NegativeTransport

/-!
# Linearity of Schauenburg's comparison and transport to the target center
-/

open CategoryTheory MonoidalCategory Limits TensorCat

universe v w u u'

namespace PeelingOff.Schauenburg

noncomputable section

section Comparison

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    (A : P) [MonObj A] [IsCommMonObj A]
    [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [Preadditive P] [MonoidalPreadditive P]

instance K_additive : (K A).Additive where
  map_add := DrinfeldCenter.hom_ext (RightMod.hom_ext rfl)

instance K_linear [Linear ℂ P] [MonoidalLinear ℂ P] : (K A).Linear ℂ where
  map_smul _ _ := DrinfeldCenter.hom_ext (RightMod.hom_ext rfl)

end Comparison

section Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {R : Type u'} [Category.{w} R] [MonoidalCategory R]
    (e : C ≌ R) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- Transport the comparison back to the center of C along e. -/
def push : DrinfeldCenter R ⥤ DrinfeldCenter C :=
  CenterTransport.centerFunctor e.symm

instance push_braided : (push e).Braided :=
  CenterTransport.centerFunctorBraided e.symm

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive R] [MonoidalPreadditive R]
    [e.functor.Additive]

instance push_additive : (push e).Additive where
  map_add := DrinfeldCenter.hom_ext e.inverse.map_add

instance push_linear [Linear ℂ C] [MonoidalLinear ℂ C] [Linear ℂ R] [MonoidalLinear ℂ R]
    [e.functor.Linear ℂ] : (push e).Linear ℂ where
  map_smul f r := DrinfeldCenter.hom_ext (e.inverse.map_smul r ((DrinfeldCenter.forget R).map f))

end Transport
end
end PeelingOff.Schauenburg
