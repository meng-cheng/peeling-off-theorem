import PeelingOff.DiagonalAlgebra
import Canon.Lemmas.ModularExtension.Relative.Reconstruction
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.WittGroup.LocalDimension

/-!
# The Frobenius–Perron dimension of the local modules

Only the final product Q needs to be nondegenerate. This follows from
nondegeneracy of C and the theorem on the center of a fusion category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u₁ u₂ u₃

namespace PeelingOff

variable
    {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion ℂ C]
    {Q : Type u₃} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [HasFiniteBiproducts Q]
    [IsFusion ℂ Q]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] [j.Full]
    (T : RevBraided (RevBraided (DrinfeldCenter B)) × C ⥤ Q) [T.Monoidal]
    [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]

include hT hb in
omit [BraidedCategory B] [RightRigidCategory B]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [HasFiniteBiproducts Q] in
/-- Nondegeneracy of Z(B) ⊠ C requires no nondegeneracy hypothesis on B. -/
theorem product_nondegenerate (hC : HasTrivialMugerCenter C) :
    HasTrivialMugerCenter Q := by
  have := IsMultitensor.rigidCategory ℂ Q
  have := IsMultitensor.rigidCategory ℂ B
  have : IsFusion ℂ (DrinfeldCenter B) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  apply hasTrivialMugerCenter_of_isDeligneProduct hT.out hb.out _ hC
  exact RevBraided.hasTrivialMugerCenter_iff.mpr (RevBraided.hasTrivialMugerCenter_iff.mpr
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion ℂ (inferInstance : IsFusion ℂ B)))

variable [HasCoequalizers Q]
    [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The category of local modules in the theorem is fusion. -/
theorem local_fusion (hC : HasTrivialMugerCenter C) :
    IsFusion ℂ (LocalMod (canonicalAlgebra (negative B) j T)) :=
  LocalMod.isFusion_of_isNondegenerate ℂ (product_nondegenerate T hC) (diagonal_condensable j T)

/-- Cancel the square of the positive dimension of B. -/
theorem local_dimension [IsFusion ℂ (LocalMod (canonicalAlgebra (negative B) j T))]
    (hC : HasTrivialMugerCenter C) :
    FPdimCat ℂ (LocalMod (canonicalAlgebra (negative B) j T)) = FPdimCat ℂ C := by
  have : IsFusion ℂ (DrinfeldCenter B) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have h := LocalMod.FPdimCat_mul_FPdim_sq ℂ (product_nondegenerate T hC)
    (diagonal_condensable j T)
  rw [canonicalAlgebra.FPdim_eq (negative B) j T, hT.out.FPdimCat_eq_mul] at h
  have hZ : FPdimCat ℂ (RevBraided (RevBraided (DrinfeldCenter B))) = FPdimCat ℂ B ^ 2 :=
    DrinfeldCenter.FPdimCat_eq_sq ℂ (C := B)
  rw [hZ, mul_comm _ (FPdimCat ℂ C)] at h
  exact mul_right_cancel₀ (ne_of_gt (pow_pos (FPdimCat_pos ℂ B) 2)) h

end PeelingOff
