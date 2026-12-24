import PeelingOff.LocalEmbedding
import PeelingOff.Goal

/-!
# Comparison with Z(C)

After lifting to local modules, it suffices to compare the central local
modules with Z(C) and identify the images of the free negative modules.
This goal is independent of the choice of Q.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v w u₁ u₂ u₃ u₄

namespace PeelingOff

/-- The comparison required from center transport and Schauenburg's
construction. U will be the inclusion of C into P as the second factor. -/
def HasNegativeComparison
    {C : Type u₂} [Category.{w} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [IsFusion ℂ P]
    (A : P) [MonObj A] [IsCommMonObj A] (U : C ⥤ P) : Prop :=
  haveI : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  haveI := IsMultitensor.hasCoequalizers ℂ (DrinfeldCenter P)
  haveI : ∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  haveI : ∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  ∃ (G : LocalMod ((ofBraided P).obj A) ⥤ DrinfeldCenter C)
    (_ : G.Braided) (_ : G.Additive) (_ : G.Linear ℂ) (_ : G.Full) (_ : G.Faithful),
    ∀ Y, Nonempty (G.obj (freeNegative A (U.obj Y)) ≅ (ofReverseBraided C).obj Y)

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    [IsFusion ℂ P] [HasFiniteBiproducts P]
    {Q : Type u₄} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    [IsFusion ℂ Q] [HasFiniteBiproducts Q]
    (S : RevBraided B × C ⥤ P) [S.Monoidal]
    [Fact (IsDeligneProduct ℂ S)] [Fact (IsProdBraided S)]
    (T : RevBraided (RevBraided (DrinfeldCenter B)) × C ⥤ Q) [T.Monoidal]
    [Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] [j.Full] [j.Faithful]

/-- The comparison on the intermediate category now suffices to prove the
peeling-off statement for every chosen realization of the final product. -/
theorem peelingOff_of_comparison
    (h : HasNegativeComparison (canonicalAlgebra (𝟭 B) j S) (sndFunctor S)) :
    PeelingOffStatement j T := by
  apply peelingOff_of_centralEmbedding j T
  have := IsMultitensor.hasCoequalizers ℂ Q
  have : ∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  have := IsMultitensor.hasCoequalizers ℂ (DrinfeldCenter P)
  have : ∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  intro hC
  obtain ⟨G, gb, ga, gl, gf, gfaith, hg⟩ := h
  obtain ⟨J, jb, jf, jfaith, jt, _, hc⟩ :=
    exists_local_embedding S T j (ambientEmbedding S T hC) hC
  have := jt.additive
  have := jt.linear
  exact centralEmbedding_of_comparison J G
    (fun Y => freeNegative (canonicalAlgebra (𝟭 B) j S) ((sndFunctor S).obj Y)) hc hg

end PeelingOff
