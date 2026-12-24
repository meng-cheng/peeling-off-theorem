import Canon.Lemmas.TensorCat.WittRelation.CenterProduct
import Canon.Lemmas.DrinfeldCenter.Factorization

/-!
# Restriction of the center product

The product of the two positive lifts is the positive lift of the product.
When only the second lift is positive, the pair still centralizes the
negative lift of the second factor.
-/

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter Functor.LaxMonoidal

universe w v u₁ u₂ u₃

namespace PeelingOff

variable {k : Type w} [Field k]
    {A : Type u₁} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
    [Preadditive A] [Linear k A]
    {C : Type u₂} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear k C]
    {P : Type u₃} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    [Preadditive P] [Linear k P] [MonoidalPreadditive P]
    {S : A × C ⥤ P} [S.Monoidal] (hS : IsDeligneProduct k S) (hb : IsProdBraided S)

include hb in
/-- A positive crossing in the first factor and a positive lift in the second
give the positive crossing in the product. -/
private theorem pair_positive (Z : DrinfeldCenter A) (X : C) (a : A) (Y : C)
    (ha : (halfBraiding Z a).hom = (β_ ((forget A).obj Z) a).hom) :
    (halfBraiding (pairObj hS Z ((ofBraided C).obj X)) (S.obj (a, Y))).hom =
      (β_ (S.obj ((forget A).obj Z, X)) (S.obj (a, Y))).hom := by
  rw [halfBraiding_pairObj_obj]
  apply (cancel_mono (μ S (a, Y) ((forget A).obj Z, X))).mp
  refine (pushHalfBraiding_comp_μ S (prodHalfBraiding Z ((ofBraided C).obj X)) (a, Y)).trans ?_
  change μ S ((forget A).obj Z, X) (a, Y) ≫
    S.map (Prod.mkHom (halfBraiding Z a).hom (β_ X Y).hom) = _
  rw [ha]
  exact hb _ _ _ _

include hb in
/-- The first center factor is arbitrary. The crossing at its unit is
forced, so only the second factor contributes to this double braiding. -/
theorem centralize_pair_negative (Z : DrinfeldCenter A) (X Y : C) :
    Centralize ((pairFunctor hS).obj (Z, (ofBraided C).obj X))
      ((ofReverseBraided P).obj (S.obj (𝟙_ A, Y))) := by
  apply (@centralize_obj_ofBraided_iff P _ _ (reverseBraiding P) _ _).mpr
  apply pair_positive hS hb Z X (𝟙_ A) Y
  rw [braiding_tensorUnit_right]
  have h := congrArg Center.Hom.f (braiding_tensorUnit_right (show Center A from Z))
  rw [Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at h
  exact h

/-- The comparison is identity on underlying objects of P. -/
private noncomputable def restrictionHom (p : A × C) :
    (pairFunctor hS).obj ((ofBraided A).obj p.1, (ofBraided C).obj p.2) ⟶
      (ofBraided P).obj (S.obj p) :=
  homMk (𝟙 (S.obj p)) (comm_of_forall_obj hS
    (Z := pairObj hS ((ofBraided A).obj p.1) ((ofBraided C).obj p.2))
    (Z' := (ofBraided P).obj (S.obj p))
    (f := 𝟙 (S.obj p)) fun q => by
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact (pair_positive hS hb ((ofBraided A).obj p.1) p.2 q.1 q.2 rfl).symm)

/-- Restricting the center pair to both positive lifts recovers the positive
lift of the original product. -/
noncomputable def centerRestriction :
    (ofBraided A).prod (ofBraided C) ⋙ pairFunctor hS ≅ S ⋙ ofBraided P :=
  NatIso.ofComponents (fun p => by
    have : IsIso ((forget P).map (restrictionHom hS hb p)) :=
      inferInstanceAs (IsIso (𝟙 (S.obj p)))
    have := isIso_of_reflects_iso (restrictionHom hS hb p) (forget P)
    exact asIso (restrictionHom hS hb p)) fun {p q} f => hom_ext <| by
      change S.map f ≫ 𝟙 (S.obj q) = 𝟙 (S.obj p) ≫ S.map f
      rw [Category.comp_id, Category.id_comp]

instance centerRestriction_monoidal : (centerRestriction hS hb).hom.IsMonoidal where
  unit := hom_ext <| by
    change (ε S ≫ S.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε S
    rw [S.map_id]
    simp
  tensor p q := hom_ext <| by
    change (μ S p q ≫ S.map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 (S.obj p) ⊗ₘ 𝟙 (S.obj q)) ≫ 𝟙 _ ≫ μ S p q
    rw [S.map_id]
    simp

end PeelingOff
