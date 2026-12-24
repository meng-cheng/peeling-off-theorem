import PeelingOff.NegativeFree
import Canon.TensorCat.RightModule.Monoidal
import Canon.Lemmas.DrinfeldCenter.Forget

/-!
# Forgetting the center of a local module

The positive lift has underlying multiplication and unit equal to those of A.
No locality for the ambient braiding of the underlying right module is assumed.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.DrinfeldCenter
open scoped CategoryTheory.Obj MonObj

universe v u

namespace PeelingOff.Schauenburg

noncomputable section

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    (A : P) [MonObj A]

abbrev Mods := LocalMod ((ofBraided P).obj A)

@[simp] theorem forget_one :
    (forget P).map η[(ofBraided P).obj A] = η[A] := by
  change 𝟙 _ ≫ η[A] = _
  rw [Category.id_comp]

@[simp] theorem forget_mul :
    (forget P).map μ[(ofBraided P).obj A] = μ[A] := by
  change 𝟙 _ ≫ μ[A] = _
  rw [Category.id_comp]

/-- Forget the half-braiding but keep the right action. -/
def underlying : Mods A ⥤ RightMod A where
  obj M :=
    { X := (forget P).obj M.X
      act := (forget P).map M.act
      act_one := by
        have h := congrArg (forget P).map M.act_one
        rw [Functor.map_comp, forget_map_whiskerLeft, forget_one] at h
        exact h
      act_mul := by
        have h := congrArg (forget P).map M.act_mul
        rw [Functor.map_comp, forget_map_whiskerLeft, forget_mul, Functor.map_comp,
          forget_map_associator_inv] at h
        exact h }
  map f := ⟨(forget P).map f.1, congrArg (forget P).map f.2⟩
  map_id _ := RightMod.hom_ext rfl
  map_comp _ _ := RightMod.hom_ext rfl

end
end PeelingOff.Schauenburg
