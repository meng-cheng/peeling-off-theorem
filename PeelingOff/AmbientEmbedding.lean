import PeelingOff.CenterExtension
import PeelingOff.AlgebraTransport
import Canon.Lemmas.TensorCat.VecGForgetAction

/-!
# The ambient embedding and its diagonal algebra

Here S exhibits P = B^rev ⊠ C and T exhibits Q = Z(B) ⊠ C.
The same embedding works for every choice of j.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj

universe v u₁ u₂ u₃ u₄

namespace PeelingOff

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    {Q : Type u₄} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [MonoidalPreadditive Q]
    (S : RevBraided B × C ⥤ P) [S.Monoidal]
    [hS : Fact (IsDeligneProduct ℂ S)] [bS : Fact (IsProdBraided S)]
    (T : RevBraided (RevBraided (DrinfeldCenter B)) × C ⥤ Q) [T.Monoidal]
    [hT : Fact (IsDeligneProduct ℂ T)] [bT : Fact (IsProdBraided T)]

/-- View the double reversal as the center of the reversed category. -/
abbrev centerSource : DrinfeldCenter (RevBraided B) × C ⥤ Q := T

noncomputable instance centerSource_monoidal : (centerSource T).Monoidal :=
  inferInstanceAs T.Monoidal

/-- A braided embedding with its monoidal identification on pure tensors. -/
structure AmbientEmbedding where
  F : Q ⥤ DrinfeldCenter P
  [braided : F.Braided]
  [additive : F.Additive]
  [linear : F.Linear ℂ]
  [full : F.Full]
  [faithful : F.Faithful]
  comparison : centerSource T ⋙ F ≅ centerPair (A := RevBraided B) (S := S) hS.out
  [monoidal : comparison.hom.IsMonoidal]

attribute [instance] AmbientEmbedding.braided AmbientEmbedding.additive AmbientEmbedding.linear
  AmbientEmbedding.full AmbientEmbedding.faithful AmbientEmbedding.monoidal

/-- The choice of embedding uses only nondegeneracy of C. -/
noncomputable def ambientEmbedding [IsFusion ℂ B] [IsFusion ℂ C] [IsFusion ℂ P] [IsFusion ℂ Q]
    [MonoidalLinear ℂ Q] (hC : HasTrivialMugerCenter C) :
    AmbientEmbedding S T := by
  apply Classical.choice
  obtain ⟨F, hb, ha, hl, e, he⟩ :=
    exists_center_extension (A := RevBraided B) (S := S) hS.out (T := centerSource T) hT.out bT.out
  have hz : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  have := full_of_hasTrivialMugerCenter ℂ F (product_nondegenerate T hC) hz.unit_end.2
  have := faithful_of_monoidal ℂ F fun h => by
    have := IsFusion.simple_unit ℂ (DrinfeldCenter P)
    exact id_nonzero _ h
  exact ⟨{ F := F, comparison := e, monoidal := he }⟩

namespace AmbientEmbedding

variable {S T} (E : AmbientEmbedding S T)

omit [MonoidalPreadditive Q] bT in
/-- The image centralizes the negative copy of the second factor. -/
theorem centralizes (W : Q) (Y : C) :
    Centralize (E.F.obj W) ((ofReverseBraided P).obj ((sndFunctor S).obj Y)) :=
  centralize_extension (A := RevBraided B) (S := S) hS.out bS.out (T := centerSource T) hT.out E.F E.comparison W Y

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [MonoidalPreadditive Q] hT bT in
/-- The restriction to the first factor with its positive lift, together
with the second factor, is monoidally the positive lift of S. -/
theorem restriction :
    Functor.MonoidallyIso (((ofBraided (RevBraided B)).prod (𝟭 C) ⋙ centerSource T) ⋙ E.F)
      (S ⋙ ofBraided P) :=
  positiveRestriction (A := RevBraided B) (S := S) hS.out bS.out (T := centerSource T) E.F ⟨E.comparison, E.monoidal⟩

variable (j : B ⥤ C) [j.Braided]

private noncomputable abbrev asPositive (B : Type u₁) [Category.{v} B]
    [MonoidalCategory B] [BraidedCategory B] : B ⥤ DrinfeldCenter (RevBraided B) :=
  RevBraided.toRev (negative B)

private noncomputable instance asPositive_monoidal : (asPositive B).Monoidal :=
  (negative_braided B).toMonoidal

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [MonoidalPreadditive Q] hT bT in
/-- After precomposing with the diagonal pairing, the negative lift of B
is the positive lift for the reversed braiding. -/
theorem pairing :
    Functor.MonoidallyIso (CanonicalAlgebra.pairFunctor (negative B) j T ⋙ E.F)
      (CanonicalAlgebra.pairFunctor (𝟭 B) j S ⋙ ofBraided P) := by
  let D := (RevBraided.toRev (𝟭 B)).prod j
  let R := (ofBraided (RevBraided B)).prod (𝟭 C)
  have u : Functor.MonoidallyIso
      (RevBraided.toRev (𝟭 B) ⋙ ofBraided (RevBraided B))
      (asPositive B) :=
    Functor.MonoidallyIso.id_comp (ofBraided (RevBraided B))
  have v := (Functor.MonoidallyIso.prod_comp (RevBraided.toRev (𝟭 B)) j
    (ofBraided (RevBraided B)) (𝟭 C)).trans
    (prodComparison u (Functor.MonoidallyIso.comp_id j))
  have w := (Functor.MonoidallyIso.assoc D R (centerSource T)).comp_right E.F
  exact ((v.symm.comp_right (centerSource T)).comp_right E.F).trans <| w.trans <|
    (Functor.MonoidallyIso.assoc D (R ⋙ centerSource T) E.F).trans <|
    (E.restriction.comp_left D).trans (Functor.MonoidallyIso.assoc D S (ofBraided P)).symm

variable [RightRigidCategory B] [IsFusion ℂ B] [HasFiniteBiproducts Q] [HasFiniteBiproducts P]
    [j.Additive] [j.Linear ℂ]

omit bT in
/-- The image of the final diagonal is isomorphic as an algebra to the
positive central lift of the absorption algebra. -/
theorem diagonal :
    ∃ i : E.F.obj (canonicalAlgebra (negative B) j T) ≅
        (ofBraided P).obj (canonicalAlgebra (𝟭 B) j S), IsMonHom i.hom := by
  obtain ⟨e, he⟩ := E.pairing j
  have := additive_ofBraided (C := P)
  exact canonicalAlgebra_iso (negative B) j T (𝟭 B) j S E.F (ofBraided P) e

end AmbientEmbedding

/-- Milestone 2. A single exact braided embedding realizes the functor on
pure tensors, identifies the two algebras and centralizes the specified
negative factor. Here the first variable of T is Z(B), in Canon's order. -/
theorem exists_ambient_embedding
    [RightRigidCategory B] [IsFusion ℂ B] [IsFusion ℂ C] [IsFusion ℂ P] [IsFusion ℂ Q]
    [HasFiniteBiproducts P] [HasFiniteBiproducts Q] [MonoidalLinear ℂ Q]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] (hC : HasTrivialMugerCenter C) :
    ∃ (F : Q ⥤ DrinfeldCenter P) (_ : F.Braided) (_ : F.Full) (_ : F.Faithful),
      IsTensorFunctor ℂ F ∧
      Functor.MonoidallyIso (centerSource T ⋙ F)
        (centerPair (A := RevBraided B) (S := S) hS.out) ∧
      (∃ i : F.obj (canonicalAlgebra (negative B) j T) ≅
        (ofBraided P).obj (canonicalAlgebra (𝟭 B) j S), IsMonHom i.hom) ∧
      ∀ W Y, Centralize (F.obj W) ((ofReverseBraided P).obj ((sndFunctor S).obj Y)) := by
  let E := ambientEmbedding S T hC
  refine ⟨E.F, E.braided, E.full, E.faithful, ?_, ⟨E.comparison, E.monoidal⟩,
    E.diagonal j, E.centralizes⟩
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  let := IsLocallyFinite.toAbelian ℂ (DrinfeldCenter P)
  have := preservesFiniteLimits_of_isSemisimple ℂ E.F
  have := preservesFiniteColimits_of_isSemisimple ℂ E.F
  exact IsTensorFunctor.of_instances E.F

end PeelingOff
