import PeelingOff.Statement
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.TensorCat.DeligneProductBox

/-!
# Choosing the intermediate Deligne product

Canon constructs a product by finite families of pairs. This lets the
argument use an arbitrary display of Bʳᵉᵛ ⊠ C internally while the statement
only mentions the specified display of Z(B) ⊠ C.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe v u₁ u₂

namespace PeelingOff

attribute [local instance] matCompletionLinear

/-- Discharge the auxiliary choice of a braided fusion product of Bʳᵉᵛ and C. -/
theorem withAuxiliaryProduct
    (B : Type u₁) [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [IsFusion ℂ B]
    (C : Type u₂) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    {p : Prop}
    (h : ∀ {P : Type (max 1 u₁ u₂)} [Category.{v} P] [Preadditive P] [Linear ℂ P]
      [MonoidalCategory P] [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
      [IsFusion ℂ P] [HasFiniteBiproducts P] (S : RevBraided B × C ⥤ P) [S.Monoidal]
      [Fact (IsDeligneProduct ℂ S)] [Fact (IsProdBraided S)], p) : p := by
  have hS := DeligneProduct.isDeligneProduct_box ℂ (RevBraided B) C
  have hb := DeligneProduct.isProdBraided_box ℂ (RevBraided B) C
  have : IsFusion ℂ (DeligneProduct ℂ (RevBraided B) C) := hS.isFusion
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ (RevBraided B) C)
  have : Fact (IsDeligneProduct ℂ (DeligneProduct.box ℂ (RevBraided B) C)) := ⟨hS⟩
  have : Fact (IsProdBraided (DeligneProduct.box ℂ (RevBraided B) C)) := ⟨hb⟩
  exact h (DeligneProduct.box ℂ (RevBraided B) C)

end PeelingOff
