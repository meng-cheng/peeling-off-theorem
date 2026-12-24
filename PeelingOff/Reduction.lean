import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.Functor

/-!
# Reduction to a central embedding

This is the last step of the shortened proof. It only uses the restriction
of the comparison functor to the local modules. The distinguished factor
is specified by its actual image, so no abstract cancellation is used.
-/

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.DrinfeldCenter
open CategoryTheory.Functor.LaxMonoidal

universe v v' u u'

namespace PeelingOff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Centralizing the negative copy of C forces the positive half-braiding. -/
theorem positive_crossing (Z : DrinfeldCenter C) (Y : C)
    (h : Centralize Z ((ofReverseBraided C).obj Y)) :
    (halfBraiding Z Y).hom = (β_ ((forget C).obj Z) Y).hom :=
  (@centralize_obj_ofBraided_iff C _ _ (reverseBraiding C) Z Y).mp h

variable {X : Type u'} [Category.{v'} X] [MonoidalCategory X] [BraidedCategory X]

/-- The central embedding used in the shortened proof. -/
def HasCentralEmbedding (X : Type u') (C : Type u)
    [Category.{v'} X] [MonoidalCategory X] [BraidedCategory X] [Preadditive X] [Linear ℂ X]
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] : Prop :=
  ∃ (H : X ⥤ DrinfeldCenter C) (_ : H.Braided) (_ : H.Additive) (_ : H.Linear ℂ)
    (_ : H.Full) (_ : H.Faithful), ∀ x y, Centralize (H.obj x) ((ofReverseBraided C).obj y)

/-- Interface for the comparison construction. In the application D consists
of local modules in Z(P). For each y one needs only a single local module
over the negative copy of y, with its image identified in Z(C). -/
theorem centralEmbedding_of_comparison [Preadditive X] [Linear ℂ X]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    [Preadditive D] [Linear ℂ D]
    (J : X ⥤ D) [J.Braided] [J.Additive] [J.Linear ℂ] [J.Full] [J.Faithful]
    (G : D ⥤ DrinfeldCenter C) [G.Braided] [G.Additive] [G.Linear ℂ] [G.Full] [G.Faithful]
    (L : C → D) (hc : ∀ x y, Centralize (J.obj x) (L y))
    (hL : ∀ y, Nonempty (G.obj (L y) ≅ (ofReverseBraided C).obj y)) :
    HasCentralEmbedding X C := by
  refine ⟨J ⋙ G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro x y
  exact Centralize.of_iso_right (hL y).some (Centralize.map G (hc x y))

omit [MonoidalCategory X] [BraidedCategory X] in
/-- On this centralizer, forgetting a half-braiding loses no morphisms. -/
theorem full_forget (H : X ⥤ DrinfeldCenter C) [H.Full]
    (hc : ∀ x y, Centralize (H.obj x) ((ofReverseBraided C).obj y)) :
    (H ⋙ forget C).Full where
  map_surjective {x x'} f := by
    let g : (forget C).obj (H.obj x) ⟶ (forget C).obj (H.obj x') := f
    let m : H.obj x ⟶ H.obj x' := homMk g fun Y => by
      rw [positive_crossing _ _ (hc x' Y), positive_crossing _ _ (hc x Y)]
      exact BraidedCategory.braiding_naturality_left g Y
    obtain ⟨a, ha⟩ := H.map_surjective m
    exact ⟨a, show (forget C).map (H.map a) = g by rw [ha]; rfl⟩

/-- The given tensor structure on the composite is braided. -/
@[instance_reducible]
noncomputable def braided_forget (H : X ⥤ DrinfeldCenter C) [H.Braided]
    (hc : ∀ x y, Centralize (H.obj x) ((ofReverseBraided C).obj y)) :
    (H ⋙ forget C).Braided where
  braided x y := by
    have he := congrArg (forget C).map (Functor.Braided.braided (F := H) x y)
    rw [Functor.map_comp, Functor.map_comp, forget_map_braiding_hom,
      positive_crossing _ _ (hc x _)] at he
    simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ,
      show ∀ a b : DrinfeldCenter C, μ (forget C) a b = 𝟙 _ from fun _ _ => rfl]
    erw [Category.id_comp, Category.id_comp]
    exact he

/-- Full faithfulness gives the inclusion in C. The dimension bound
forces essential surjectivity. -/
theorem equivalence_of_central_embedding [Preadditive X] [Linear ℂ X] [IsFusion ℂ X]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    (h : HasCentralEmbedding X C) (hd : FPdimCat ℂ C ≤ FPdimCat ℂ X) :
    IsBraidedEquivalent ℂ X C := by
  obtain ⟨H, hB, ha, hl, hf, hfaith, hc⟩ := h
  let _ := braided_forget H hc
  have := full_forget H hc
  have := essSurj_of_FPdimCat_le ℂ (H ⋙ forget C) hd
  have : (H ⋙ forget C).IsEquivalence := {}
  exact ⟨H ⋙ forget C, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end PeelingOff
