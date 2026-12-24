import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Moving a braiding reversal across a functor

Canon exposes the negative embedding with the source braiding reversed.
Its diagonal algebra expects the same tensor functor with the target
braiding reversed. No commutativity assumption on the source is needed.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

namespace PeelingOff

/-- A braided functor from the reverse of B to D is braided from B to
the reverse of D, with its original tensorator. -/
@[instance_reducible]
def reverseTarget {B D : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (F : B ⥤ D) (h : @Functor.Braided B _ _ (reverseBraiding B) D _ _ _ F) :
    @Functor.Braided B _ _ _ D _ _ (reverseBraiding D) F :=
  @Functor.Braided.mk B _ _ _ D _ _ (reverseBraiding D) F h.toMonoidal fun X Y => by
    let _ := h.toMonoidal
    have e := h.braided Y X
    change μ F Y X ≫ F.map (β_ X Y).inv = (β_ (F.obj Y) (F.obj X)).hom ≫ μ F X Y at e
    change μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj Y) (F.obj X)).inv ≫ μ F Y X
    rw [Iso.eq_inv_comp, ← Category.assoc, ← e, Category.assoc, ← F.map_comp,
      Iso.inv_hom_id, F.map_id, Category.comp_id]

end PeelingOff
