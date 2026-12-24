import PeelingOff.DiagonalAlgebra
import Canon.Lemmas.Bimod.Ambient
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.Functor

/-!
# Peeling off the center

The statement is a proposition, with no assumed proof. The product functor
T displays the chosen realization of Z(B) ⊠ C, in Canon's order of factors.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u₁ u₂ u₃

namespace PeelingOff

/-- The peeling-off assertion over ℂ, for a specified fully faithful braided
embedding j. Only C is required to have trivial Müger center. -/
def PeelingOffStatement
    {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [HasFiniteBiproducts Q]
    [IsFusion ℂ Q]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] [j.Full] [j.Faithful]
    (T : RevBraided (RevBraided (DrinfeldCenter B)) × C ⥤ Q) [T.Monoidal]
    [Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)] : Prop :=
  haveI := IsMultitensor.hasCoequalizers ℂ Q
  haveI : ∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  haveI : ∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  HasTrivialMugerCenter C →
    IsBraidedEquivalent ℂ (LocalMod (canonicalAlgebra (negative B) j T)) C

end PeelingOff
