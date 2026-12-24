import PeelingOff.AuxiliaryProduct
import PeelingOff.RightAbsorption
import PeelingOff.Schauenburg

/-!
# Peeling off the center

The intermediate product is chosen internally. Absorption verifies the
hypotheses of the Schauenburg comparison. The local embedding then lands
in the centralizer of the negative copy of C inside Z(C).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped CategoryTheory.Obj

universe v u₁ u₂ u₃ u₄

namespace PeelingOff

section Chosen

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] [j.Full]

/-- Absorption identifies the comparison on the second factor of any
braided fusion realization of the intermediate product. -/
theorem absorption_comparison
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    [IsFusion ℂ P] [HasFiniteBiproducts P]
    (S : RevBraided B × C ⥤ P) [S.Monoidal]
    [Fact (IsDeligneProduct ℂ S)] [Fact (IsProdBraided S)] :
    HasNegativeComparison (canonicalAlgebra (𝟭 B) j S) (sndFunctor S) := by
  have := IsMultitensor.hasCoequalizers ℂ P
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  have := rightAbsorption j S
  have ht := rightAbsorption_tensor_of_colimits j S
  have := ht.additive
  have := ht.linear
  exact Schauenburg.hasNegativeComparison _ (sndFunctor S) (absorption_condensable j S)

variable [j.Faithful]
    {Q : Type u₄} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    [IsFusion ℂ Q] [HasFiniteBiproducts Q]
    (T : RevBraided (RevBraided (DrinfeldCenter B)) × C ⥤ Q) [T.Monoidal]
    [Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)]

/-- For a fully faithful braided linear tensor embedding B → C with C
nondegenerate, condensing the diagonal in Z(B) ⊠ C gives C. -/
theorem peelingOff : PeelingOffStatement j T := by
  apply withAuxiliaryProduct B C
  intro P _ _ _ _ _ _ _ _ _ S sm sd sb
  exact peelingOff_of_comparison S T j (absorption_comparison j S)

end Chosen

section Canonical

attribute [local instance] matCompletionLinear

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] [j.Full] [j.Faithful]

/-- The canonical product version needs only the embedding and
nondegeneracy of C. Fusion supplies a choice of duals on B. -/
theorem peelingOff_box (hC : HasTrivialMugerCenter C) :
    let _ := IsMultitensor.rigidCategory ℂ B
    let D := RevBraided (RevBraided (DrinfeldCenter B))
    let T₀ := DeligneProduct.box ℂ D C
    have _ : IsFusion ℂ (DrinfeldCenter B) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
    have _ : IsFusion ℂ (DeligneProduct ℂ D C) :=
      (DeligneProduct.isDeligneProduct_box ℂ D C).isFusion
    have _ := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ D C)
    have _ : Fact (IsDeligneProduct ℂ T₀) := ⟨DeligneProduct.isDeligneProduct_box ℂ D C⟩
    have _ : Fact (IsProdBraided T₀) := ⟨DeligneProduct.isProdBraided_box ℂ D C⟩
    have _ := IsMultitensor.hasCoequalizers ℂ (DeligneProduct ℂ D C)
    have _ : ∀ X : DeligneProduct ℂ D C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft ℂ
    have _ : ∀ X : DeligneProduct ℂ D C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight ℂ
    IsBraidedEquivalent ℂ (LocalMod (canonicalAlgebra (negative B) j T₀)) C := by
  intro _ D T₀ _ _ _ _ _ _ _ _
  exact (peelingOff j T₀) hC

end Canonical

end PeelingOff
