import PeelingOff.ComparisonGoal

/-!
# Full faithfulness of the comparison

The local modules over the positive lift of a condensable algebra in Z(P)
have trivial Müger center. This gives fullness for any braided linear
comparison with Z(C), independently of how the comparison is constructed.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v w u₁ u₂

namespace PeelingOff

variable {P : Type u₁} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [IsFusion ℂ P]
    [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Local modules over the positive lift are nondegenerate, even for degenerate P. -/
theorem centralLocalNondegenerate {A : P} [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable ℂ A) :
    HasTrivialMugerCenter (LocalMod ((ofBraided P).obj A)) := by
  have := IsMultitensor.rigidCategory ℂ P
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  have := DrinfeldCenter.additive_ofBraided (C := P)
  have := DrinfeldCenter.linear_ofBraided (C := P) ℂ
  have := DrinfeldCenter.full_ofBraided (C := P)
  have := DrinfeldCenter.faithful_ofBraided (C := P)
  exact LocalMod.hasTrivialMugerCenter ℂ
    (hasTrivialMugerCenter_of_isFusion ℂ (inferInstance : IsFusion ℂ P))
    (isCondensable_map A ℂ (ofBraided P) hA)

/-- Every braided linear comparison from these local modules into the
center of a fusion category is fully faithful. -/
theorem comparison_full_faithful (A : P) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable ℂ A)
    {C : Type u₂} [Category.{w} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    (G : LocalMod ((ofBraided P).obj A) ⥤ DrinfeldCenter C)
    [G.Braided] [G.Additive] [G.Linear ℂ] : G.Full ∧ G.Faithful := by
  have := centralLocalFusion hA
  have hz : IsFusion ℂ (DrinfeldCenter C) := isFusion_of_isFusion_of_charZero ℂ
  refine ⟨full_of_hasTrivialMugerCenter ℂ G (centralLocalNondegenerate hA) hz.unit_end.2,
    faithful_of_monoidal ℂ G ?_⟩
  have := IsFusion.simple_unit ℂ (DrinfeldCenter C)
  exact id_nonzero _

end PeelingOff
