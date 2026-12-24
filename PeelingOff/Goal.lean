import PeelingOff.Statement
import PeelingOff.Dimension
import PeelingOff.Reduction

/-!
# The central embedding criterion

A fully faithful braided embedding of the local modules into Z(C)
centralizing the negative copy of C suffices. We need neither a product
decomposition of all local modules in Z(P) nor a cancellation theorem.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u₁ u₂ u₃

namespace PeelingOff

variable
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
    [Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)]

/-- The central embedding condition, without an essential surjectivity requirement. -/
def CentralEmbeddingGoal : Prop :=
  haveI := IsMultitensor.hasCoequalizers ℂ Q
  haveI : ∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  haveI : ∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  HasTrivialMugerCenter C →
    HasCentralEmbedding (LocalMod (canonicalAlgebra (negative B) j T)) C

/-- The final implication of the shortened proof. -/
theorem peelingOff_of_centralEmbedding (h : CentralEmbeddingGoal j T) :
    PeelingOffStatement j T := by
  have := IsMultitensor.hasCoequalizers ℂ Q
  have : ∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  intro hC
  have := local_fusion j T hC
  exact equivalence_of_central_embedding (h hC) (local_dimension j T hC).ge

end PeelingOff
