import PeelingOff.CenterRestriction
import Canon.Lemmas.ModularExtension.Relative.CentralPairs
import Canon.Lemmas.DeligneProduct.ExtensionIso
import Canon.Lemmas.TensorCat.WittRelation.CenterProduct
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.Lemmas.TensorCat.CentralizeSum
import PeelingOff.Dimension

/-!
# Embedding the ambient product into the center

Extend the explicit functor on pairs, retaining its monoidal comparison.
Nondegeneracy of the source gives fullness of the resulting braided functor.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter FurtherTheory.RTDefect

universe v u₁ u₂ u₃ u₄

namespace PeelingOff

/-- Monoidal comparisons can be taken componentwise. -/
theorem prodComparison {U V W Z : Type*}
    [Category* U] [MonoidalCategory U] [Category* V] [MonoidalCategory V]
    [Category* W] [MonoidalCategory W] [Category* Z] [MonoidalCategory Z]
    {F F' : U ⥤ V} [F.Monoidal] [F'.Monoidal]
    {G G' : W ⥤ Z} [G.Monoidal] [G'.Monoidal]
    (hf : Functor.MonoidallyIso F F') (hg : Functor.MonoidallyIso G G') :
    Functor.MonoidallyIso (F.prod G) (F'.prod G') := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨g, hg⟩ := hg
  exact ⟨NatIso.prod f g, ⟨Prod.ext hf.unit hg.unit,
    fun p q => Prod.ext (hf.tensor p.1 q.1) (hg.tensor p.2 q.2)⟩⟩

variable {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [MonoidalPreadditive P]
    {S : A × C ⥤ P} [S.Monoidal] (hS : IsDeligneProduct ℂ S)

/-- The two factors are Z(A) and the positive copy of C in Z(C). -/
noncomputable abbrev centerPair : DrinfeldCenter A × C ⥤ DrinfeldCenter P :=
  (𝟭 (DrinfeldCenter A)).prod (ofBraided C) ⋙ pairFunctor hS

variable [MonoidalPreadditive A] [MonoidalLinear ℂ A] [MonoidalLinear ℂ P]

/-- Bilinearity follows by forgetting to the given functor S on pairs. -/
theorem centerPair_bilinear : FurtherTheory.RTDefect.IsBilinear ℂ (centerPair hS) := by
  intro X X' Y Y'
  obtain ⟨e, he⟩ := hS.exists_homEquiv ((forget A).obj X) ((forget A).obj X') Y Y'
  refine ⟨TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun (f : X ⟶ X') (g : Y ⟶ Y') => (centerPair hS).map (Prod.mkHom f g))
    ?_ ?_ ?_ ?_), fun _ _ => rfl⟩
  · intro f f' g
    exact hom_ext (map_add_left_of_tmul e.toLinearMap he ((forget A).map f) ((forget A).map f') g)
  · intro c f g
    exact hom_ext (map_smul_left_of_tmul e.toLinearMap he c ((forget A).map f) g)
  · intro f g g'
    exact hom_ext (map_add_right_of_tmul e.toLinearMap he ((forget A).map f) g g')
  · intro c f g
    exact hom_ext (map_smul_right_of_tmul e.toLinearMap he c ((forget A).map f) g)

variable {Q : Type u₄} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    {T : DrinfeldCenter A × C ⥤ Q} [T.Monoidal]

attribute [local instance] BraidedDualizability.ProductExtension.pairBraiding in
/-- Extend on all objects, with a monoidal comparison on pure tensors. -/
theorem exists_center_extension [IsFusion ℂ P]
    (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) :
    ∃ (F : Q ⥤ DrinfeldCenter P) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ)
      (e : T ⋙ F ≅ centerPair hS), NatTrans.IsMonoidal e.hom := by
  have := hT.hasFiniteBiproducts
  have : IsFusion ℂ (DrinfeldCenter P) := isFusion_of_isFusion_of_charZero ℂ
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (DrinfeldCenter P)
  let _ : T.Braided := { braided := fun p q => hb p.1 q.1 p.2 q.2 }
  let _ : (pairFunctor hS).Braided :=
    { braided := fun p q => isProdBraided_pairFunctor hS p.1 q.1 p.2 q.2 }
  let _ : ((𝟭 (DrinfeldCenter A)).prod (ofBraided C)).Braided :=
    { braided := fun p q => Prod.ext
        (Functor.LaxBraided.braided (F := 𝟭 (DrinfeldCenter A)) p.1 q.1)
        (Functor.LaxBraided.braided (F := ofBraided C) p.2 q.2) }
  exact hT.generates.exists_braided_extension ((centerPair_bilinear hS).isLinearOver hT)

variable [BraidedCategory P]

omit [MonoidalLinear ℂ P] [MonoidalCategory Q] [BraidedCategory Q] [MonoidalPreadditive Q]
    [MonoidalLinear ℂ Q] [T.Monoidal] in
/-- Centralization is preserved by sums of pure tensors. -/
theorem centralize_extension [BraidedCategory A] (hb : IsProdBraided S) (hT : IsDeligneProduct ℂ T)
    (F : Q ⥤ DrinfeldCenter P) [F.Additive] (e : T ⋙ F ≅ centerPair hS)
    (W : Q) (Y : C) :
    Centralize (F.obj W) ((ofReverseBraided P).obj ((sndFunctor S).obj Y)) := by
  obtain ⟨n, Z, X, π, ι, hi⟩ := hT.exists_sum_comp_eq_id W
  refine Centralize.of_sum_comp_eq_id (fun i => F.map (π i)) (fun i => F.map (ι i)) ?_ ?_
  · simp only [← F.map_comp, ← F.map_sum, hi, F.map_id]
  · intro i
    exact Centralize.of_iso_left (e.app (Z i, X i)).symm
      (centralize_pair_negative hS hb (Z i) (X i) Y)

omit [MonoidalLinear ℂ A] [MonoidalPreadditive A] [MonoidalLinear ℂ P] [MonoidalPreadditive Q]
    [Preadditive Q] [Linear ℂ Q]
    [MonoidalLinear ℂ Q] [BraidedCategory Q] in
/-- Restricting F to the positive copy of A gives the positive lift of S. -/
theorem positiveRestriction [BraidedCategory A] (hb : IsProdBraided S)
    (F : Q ⥤ DrinfeldCenter P) [F.Monoidal] (h : Functor.MonoidallyIso (T ⋙ F) (centerPair hS)) :
    Functor.MonoidallyIso (((ofBraided A).prod (𝟭 C) ⋙ T) ⋙ F) (S ⋙ ofBraided P) := by
  let D := (ofBraided A).prod (𝟭 C)
  let R := (𝟭 (DrinfeldCenter A)).prod (ofBraided C)
  have u : Functor.MonoidallyIso (D ⋙ R) ((ofBraided A).prod (ofBraided C)) :=
    (Functor.MonoidallyIso.prod_comp _ _ _ _).trans
      (prodComparison (Functor.MonoidallyIso.comp_id _) (Functor.MonoidallyIso.id_comp _))
  exact (Functor.MonoidallyIso.assoc D T F).trans <| (h.comp_left D).trans <|
    (Functor.MonoidallyIso.assoc D R (pairFunctor hS)).symm.trans <|
    (u.comp_right (pairFunctor hS)).trans ⟨centerRestriction hS hb, inferInstance⟩

end PeelingOff
