/-
Adapted from Canon.Lemmas.TensorCat.RightModule.LocalCentre.
Copyright 2026 Anthropic PBC. Licensed under Apache-2.0. See LICENSE and NOTICE.
Modified to lift the tensor isomorphisms obtained by forgetting from Z(P).
-/
import PeelingOff.SchauenburgHalf
import PeelingOff.SchauenburgTensor

/-!
# Braided monoidality of the Schauenburg comparison

The unit and tensor isomorphisms of the underlying module functor are
central. We verify the crossing formulas on representatives of the
relative tensor products, where centrality reduces to the corresponding
identity for the quotient map in Z(P).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.RightMod TensorCat.DrinfeldCenter Functor.LaxMonoidal
open scoped CategoryTheory.Obj

universe v u

namespace PeelingOff.Schauenburg

noncomputable section

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    (A : P) [MonObj A] [IsCommMonObj A]
    [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

set_option backward.isDefEq.respectTransparency false

@[reassoc]
private theorem unit_crossing (V : RightMod A) :
    tensorπ (𝟙_ (RightMod A)) V ≫
        (halfBraiding (𝟙_ (DrinfeldCenter (RightMod A))) V).hom.1 =
      (β_ A V.X).hom ≫ tensorπ V (𝟙_ (RightMod A)) := by
  rw [halfBraiding_unit, Iso.trans_hom, Iso.symm_hom, comp_val, ← Category.assoc,
    tensorπ_leftUnitor]
  let r := (RightMod.forget A).mapIso (ρ_ V)
  change _ ≫ r.inv = _
  rw [Iso.comp_inv_eq, Category.assoc]
  exact congrArg ((β_ A V.X).hom ≫ ·) (tensorπ_rightUnitor V).symm

@[simp] theorem forget_K (M : Mods A) :
    (DrinfeldCenter.forget (RightMod A)).obj ((K A).obj M) = (underlying A).obj M := rfl

variable [HasCoequalizers (DrinfeldCenter P)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : DrinfeldCenter P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [PreservesFiniteColimits (DrinfeldCenter.forget P)]

private def unitMap : 𝟙_ (DrinfeldCenter (RightMod A)) ⟶ (K A).obj (𝟙_ (Mods A)) :=
  homMk (ε (underlying A)) (by
    intro V
    refine RightMod.hom_ext ((cancel_epi (tensorπ (𝟙_ (RightMod A)) V)).mp ?_)
    simp only [comp_val]
    erw [reassoc_of% (tensorπ_whiskerRight (ε (underlying A)) V), tensorπ_half,
      unit_crossing_assoc, tensorπ_whiskerLeft, ε_val,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl)

set_option maxHeartbeats 1000000 in
private def tensorMap (M N : Mods A) : (K A).obj M ⊗ (K A).obj N ⟶ (K A).obj (M ⊗ N) :=
  homMk (μ (underlying A) M N) (by
    intro V
    let U := underlying A
    have : Epi (tensorπ (U.obj M) (U.obj N) ▷ V.X) :=
      inferInstanceAs (Epi ((tensorRight V.X).map (coequalizer.π _ _)))
    refine RightMod.hom_ext ((cancel_epi (tensorπ (U.obj M ⊗ U.obj N) V)).mp
      ((cancel_epi (tensorπ (U.obj M) (U.obj N) ▷ V.X)).mp ?_))
    rw [halfBraiding_tensorObj]
    simp only [comp_val, Category.assoc, forget_K]
    rw [reassoc_of% (tensorπ_whiskerRight (μ (underlying A) M N) V), tensorπ_half,
      ← comp_whiskerRight_assoc, tensorπ_μ, halfBraiding_comm_assoc, halfBraiding_tensorObj,
      tensorπ_associator_assoc]
    simp only [Category.assoc]
    erw [reassoc_of% (tensorπ_whiskerLeft (U.obj M) (halfBraiding ((K A).obj N) V).hom),
      ← whiskerLeft_comp_assoc, tensorπ_half, whiskerLeft_comp, Category.assoc,
      tensorπ_associator_inv_assoc,
      reassoc_of% (tensorπ_whiskerRight (halfBraiding ((K A).obj M) V).hom (U.obj N)),
      ← comp_whiskerRight_assoc, tensorπ_half, comp_whiskerRight, Category.assoc,
      tensorπ_associator_assoc, tensorπ_whiskerLeft, ← whiskerLeft_comp_assoc, tensorπ_μ]
    rfl)

/-- The tensor comparison is the unique lift of the underlying comparison. -/
instance K_monoidal : (K A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := @Center.isoMk _ _ _ _ _ (unitMap A)
        (inferInstanceAs (IsIso (ε (underlying A))))
      μIso M N := @Center.isoMk _ _ _ _ _ (tensorMap A M N)
        (inferInstanceAs (IsIso (μ (underlying A) M N)))
      μIso_hom_natural_left f N :=
        DrinfeldCenter.hom_ext ((underlyingCore A).μIso_hom_natural_left f N)
      μIso_hom_natural_right M f :=
        DrinfeldCenter.hom_ext ((underlyingCore A).μIso_hom_natural_right M f)
      associativity M N L := DrinfeldCenter.hom_ext ((underlyingCore A).associativity M N L)
      left_unitality M := DrinfeldCenter.hom_ext ((underlyingCore A).left_unitality M)
      right_unitality M := DrinfeldCenter.hom_ext ((underlyingCore A).right_unitality M) }

/-- Crossing two local modules before or after comparison agrees. -/
instance K_braided : (K A).Braided where
  braided M N := by
    refine DrinfeldCenter.hom_ext (RightMod.hom_ext
      ((cancel_epi (tensorπ ((underlying A).obj M) ((underlying A).obj N))).mp ?_))
    change _ ≫ (μ (underlying A) M N ≫ (underlying A).map (β_ M N).hom).1 =
      _ ≫ ((halfBraiding ((K A).obj M) ((underlying A).obj N)).hom ≫ μ (underlying A) N M).1
    simp only [comp_val]
    erw [tensorπ_μ_assoc, tensorπ_half_assoc, tensorπ_μ]
    exact congrArg (DrinfeldCenter.forget P).map (LocalMod.tensorπ_braiding M N)

end
end PeelingOff.Schauenburg
