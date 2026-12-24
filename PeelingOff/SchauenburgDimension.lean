import PeelingOff.ComparisonFull
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.WittGroup.LocalDimension

/-!
# Frobenius–Perron dimensions in Schauenburg's comparison

Both sides have dimension `FPdimCat ℂ P ^ 2 / FPdim A ^ 2`. We work with
the product formulas to avoid division until cancelling the common factor.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v u

namespace PeelingOff.Schauenburg

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [IsFusion ℂ P]
    (A : P) [MonObj A] [IsCommMonObj A]
    [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [IsFusion ℂ (RightMod A)]

/-- Compute the dimension of right modules using retracts of free modules
for the reverse braiding. Reversing the braiding leaves dimensions unchanged. -/
theorem right_dimension (hA : IsCondensable ℂ A) :
    FPdimCat ℂ (RightMod A) * FPdim A = FPdimCat ℂ P := by
  have : IsIdempotentComplete P :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := ℂ)
  have hrev : IsCondensable ℂ (RevBraided.of A) := ⟨inferInstance, hA.2.1, hA.2.2⟩
  have : IsFusion ℂ (ProjMod (RevBraided.of A)) := ProjMod.isFusion ℂ hrev
  rw [← FPdimCat_eq_of_isTensorEquivalent ℂ (RightMod.isTensorEquivalent_projMod ℂ A hA.2.1)]
  exact ProjMod.FPdimCat_mul_FPdim ℂ (A := RevBraided.of A)

variable [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [IsFusion ℂ (LocalMod ((ofBraided P).obj A))]
    [IsFusion ℂ (DrinfeldCenter (RightMod A))]

/-- The source and target of Schauenburg's comparison have equal dimension. -/
theorem dimension (hA : IsCondensable ℂ A) :
    FPdimCat ℂ (DrinfeldCenter (RightMod A)) =
      FPdimCat ℂ (LocalMod ((ofBraided P).obj A)) := by
  have := IsMultitensor.rigidCategory ℂ P
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  have := DrinfeldCenter.additive_ofBraided (C := P)
  have := DrinfeldCenter.linear_ofBraided (C := P) ℂ
  have := DrinfeldCenter.full_ofBraided (C := P)
  have := DrinfeldCenter.faithful_ofBraided (C := P)
  have h := LocalMod.FPdimCat_mul_FPdim_sq ℂ
    (hasTrivialMugerCenter_of_isFusion ℂ (inferInstance : IsFusion ℂ P))
    (isCondensable_map A ℂ (ofBraided P) hA)
  let _ := IsLocallyFinite.toAbelian ℂ (DrinfeldCenter P)
  have := preservesFiniteLimits_of_isSemisimple ℂ (ofBraided P)
  have := preservesFiniteColimits_of_isSemisimple ℂ (ofBraided P)
  rw [FrobeniusPerron.FPdim_map_obj ℂ ℂ (ofBraided P) A, DrinfeldCenter.FPdimCat_eq_sq ℂ] at h
  have hpos : 0 < FPdim A := lt_of_lt_of_le one_pos (ProjMod.one_le_FPdim ℂ hA.2.2)
  refine mul_right_cancel₀ (pow_pos hpos 2).ne' ?_
  rw [DrinfeldCenter.FPdimCat_eq_sq ℂ, ← mul_pow, right_dimension A hA, h]

end PeelingOff.Schauenburg
