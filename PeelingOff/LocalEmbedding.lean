import PeelingOff.AmbientEmbedding
import PeelingOff.LocalTensor
import PeelingOff.NegativeFree
import Canon.Lemmas.TensorCat.WittGroup.CenterCancellation

/-!
# Lifting the ambient embedding to local modules

The lift lands in the category of local modules in Z(P) over the positive
central lift of A. Its image centralizes free induction from the negative
copy of the second factor of P.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v u₁ u₂ u₃ u₄

namespace PeelingOff

section Fusion

variable {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    [IsFusion ℂ P] [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The lifted algebra is condensable and Z(P) is nondegenerate even if P is degenerate. -/
theorem centralLocalFusion {A : P} [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable ℂ A) :
    IsFusion ℂ (LocalMod ((ofBraided P).obj A)) := by
  have := IsMultitensor.rigidCategory ℂ P
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  have := DrinfeldCenter.additive_ofBraided (C := P)
  have := DrinfeldCenter.linear_ofBraided (C := P) ℂ
  have := DrinfeldCenter.full_ofBraided (C := P)
  have := DrinfeldCenter.faithful_ofBraided (C := P)
  exact LocalMod.isFusion_of_isNondegenerate ℂ
    (hasTrivialMugerCenter_of_isFusion ℂ (inferInstance : IsFusion ℂ P))
    (isCondensable_map A ℂ (ofBraided P) hA)

end Fusion

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion ℂ C]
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
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] [j.Full]

section Lift

variable [HasCoequalizers Q]
    [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The lifted tensor functor has the prescribed underlying functor and
centralizes the free negative factor. -/
theorem exists_local_embedding (E : AmbientEmbedding S T) (hC : HasTrivialMugerCenter C) :
    ∃ (J : LocalMod (canonicalAlgebra (negative B) j T) ⥤
          LocalMod ((ofBraided P).obj (canonicalAlgebra (𝟭 B) j S)))
        (_ : J.Braided) (_ : J.Full) (_ : J.Faithful),
      IsTensorFunctor ℂ J ∧
      J ⋙ LocalMod.forget _ = LocalMod.forget _ ⋙ E.F ∧
      ∀ M Y, Centralize (J.obj M)
        (freeNegative (canonicalAlgebra (𝟭 B) j S) ((sndFunctor S).obj Y)) := by
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  have := local_fusion j T hC
  have := centralLocalFusion (absorption_condensable j S)
  obtain ⟨i, hi⟩ := E.diagonal j
  have : PreservesFiniteColimits E.F := by
    let := IsLocallyFinite.toAbelian ℂ (DrinfeldCenter P)
    exact preservesFiniteColimits_of_isSemisimple ℂ E.F
  let J := localLift E.F i
  refine ⟨J, inferInstance, inferInstance, inferInstance, ?_, rfl, ?_⟩
  · let := IsLocallyFinite.toAbelian ℂ
      (LocalMod ((ofBraided P).obj (canonicalAlgebra (𝟭 B) j S)))
    have := preservesFiniteLimits_of_isSemisimple ℂ J
    have := preservesFiniteColimits_of_isSemisimple ℂ J
    exact IsTensorFunctor.of_instances J
  · intro M Y
    exact centralizes_freeNegative _ _ (J.obj M) (E.centralizes M.X Y)

end Lift
end PeelingOff
