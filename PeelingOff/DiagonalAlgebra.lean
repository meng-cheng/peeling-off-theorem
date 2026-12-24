import PeelingOff.ReverseTarget
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.Regular

/-!
# Both specializations of the canonical algebra

We write the dual in the first factor, as in Canon. In the intermediate
product this factor is the reverse of B. In the final product it is the
center of B, via the negative embedding. We only reverse braidings, never
the order of the tensor product.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u₁ u₂ u₃

namespace PeelingOff

section Embedding

variable (B : Type u₁) [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The half-braiding on b at U is the inverse of the crossing from U ⊗ b.
The target reversal lets us pass B itself to Canon's canonical algebra. -/
noncomputable def negative : B ⥤ RevBraided (DrinfeldCenter B) :=
  RevBraided.toRev (DrinfeldCenter.ofReverseBraided B)

noncomputable instance negative_braided : (negative B).Braided :=
  reverseTarget (DrinfeldCenter.ofReverseBraided B) (DrinfeldCenter.ofReverseBraidedBundle B).2

instance negative_full : (negative B).Full :=
  DrinfeldCenter.full_ofReverseBraided (C := B)

instance negative_faithful : (negative B).Faithful :=
  DrinfeldCenter.faithful_ofReverseBraided (C := B)

variable [Preadditive B] [MonoidalPreadditive B]

instance negative_additive : (negative B).Additive :=
  DrinfeldCenter.additive_ofReverseBraided (C := B)

instance negative_linear [Linear ℂ B] [MonoidalLinear ℂ B] : (negative B).Linear ℂ :=
  DrinfeldCenter.linear_ofReverseBraided (C := B) ℂ

end Embedding

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion ℂ C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] [j.Full]

/-- The diagonal used for absorption in B with reversed braiding times C. -/
theorem absorption_condensable (T : RevBraided B × C ⥤ P) [T.Monoidal]
    [Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)] :
    IsCondensable ℂ (canonicalAlgebra (𝟭 B) j T) :=
  canonicalAlgebra.isCondensable (𝟭 B) j T

/-- The diagonal in Z(B) times C. The two reversals restore the braiding
of the center. The first copy of B is embedded with negative half-braiding. -/
theorem diagonal_condensable
    (T : RevBraided (RevBraided (DrinfeldCenter B)) × C ⥤ P) [T.Monoidal]
    [Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)] :
    IsCondensable ℂ (canonicalAlgebra (negative B) j T) := by
  have : IsFusion ℂ (DrinfeldCenter B) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  exact canonicalAlgebra.isCondensable (negative B) j T

end PeelingOff
