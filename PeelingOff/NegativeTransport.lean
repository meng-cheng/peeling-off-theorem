import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# Detecting the negative central lift through an equivalence

The half-braiding of Z need only be computed on the objects in the image
of the equivalence. A compatible underlying isomorphism then lifts to an
isomorphism of central objects, which can be transported back to C.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open TensorCat TensorCat.DrinfeldCenter TensorCat.CenterTransport

universe v w u u'

namespace PeelingOff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {R : Type u'} [Category.{w} R] [MonoidalCategory R]
    (e : C ≌ R) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- A compatible isomorphism to the image of X identifies the transported
central object with the negative lift of X. -/
theorem negative_transport (X : C) (Z : DrinfeldCenter R)
    (f : (forget R).obj Z ≅ e.functor.obj X)
    (h : ∀ Y : C, (halfBraiding Z (e.functor.obj Y)).hom ≫
        e.functor.obj Y ◁ f.hom ≫ μ e.functor Y X =
      f.hom ▷ e.functor.obj Y ≫ μ e.functor X Y ≫ e.functor.map (β_ Y X).inv) :
    Nonempty ((centerFunctor e.symm).obj Z ≅ (ofReverseBraided C).obj X) := by
  let W : Center C := (ofReverseBraided C).obj X
  let Z' : Center R := Z
  let g : Z' ⟶ (centerFunctor e).obj W :=
    ⟨f.hom, comm_of_functor_obj e Z'.2 ((centerFunctor e).obj W).2 f.hom (by
      intro Y
      rw [centerFunctor_obj_β, pushIso_functor_obj]
      apply (cancel_mono (μ e.functor Y X)).mp
      change (f.hom ▷ e.functor.obj Y ≫ μ e.functor X Y ≫ e.functor.map (β_ Y X).inv ≫
        Functor.OplaxMonoidal.δ e.functor Y X) ≫ μ e.functor Y X =
        ((halfBraiding Z (e.functor.obj Y)).hom ≫ e.functor.obj Y ◁ f.hom) ≫ μ e.functor Y X
      simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
      exact (h Y).symm)⟩
  have : IsIso g.f := inferInstanceAs (IsIso f.hom)
  exact ⟨(centerFunctor e).preimageIso (pushPullIso e Z' ≪≫ Center.isoMk g)⟩

end PeelingOff
