/-
Adapted from Canon.Lemmas.TensorCat.RightModule.LocalHalfBraiding.
Copyright 2026 Anthropic PBC. Licensed under Apache-2.0. See LICENSE and NOTICE.
Modified to descend the central structure of a local module in Z(P).
-/
import PeelingOff.SchauenburgBase

/-!
# Half-braiding of a central local module with right modules

The descent argument adapts Canon's `RightModule.LocalHalfBraiding`.
Here the crossing of M with V is the specified central structure of M.
The crossing of the algebra with V is still the ambient braiding.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.RightMod
open scoped CategoryTheory.Obj

universe v u

namespace PeelingOff.Schauenburg

noncomputable section

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    {A : P} [MonObj A] [IsCommMonObj A]
    [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section Descent

variable {M : RightMod A} (b : HalfBraiding M.X)

/-- Crossing of M ⊗ A with V, computed before applying the action. -/
private def beforeAction (V : P) : (M.X ⊗ A) ⊗ V ≅ V ⊗ (M.X ⊗ A) :=
  α_ _ _ _ ≪≫ whiskerLeftIso M.X (β_ A V) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (b.β V) A ≪≫ α_ _ _ _

variable (hl : (b.β A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act)
    (hc : ∀ V, M.act ▷ V ≫ (b.β V).hom = (beforeAction b V).hom ≫ V ◁ M.act)
    (V : RightMod A)

include hl hc in
private theorem balanced :
    M.act ▷ V.X ≫ (b.β V.X).hom ≫ tensorπ V M =
      (α_ M.X A V.X).hom ≫ M.X ◁ ((β_ A V.X).hom ≫ V.act) ≫
        (b.β V.X).hom ≫ tensorπ V M := by
  have h : V.X ◁ M.act ≫ tensorπ V M =
      V.X ◁ (b.β A).hom ≫ (α_ V.X A M.X).inv ≫ V.act ▷ M.X ≫ tensorπ V M := by
    rw [tensorπ_condition V M, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    exact congrArg (V.X ◁ · ≫ tensorπ V M) hl.symm
  rw [reassoc_of% (hc V.X), h, whiskerLeft_comp, Category.assoc,
    HalfBraiding.naturality_assoc, b.monoidal]
  simp only [beforeAction, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]

include hl hc in
private theorem balanced_inv :
    V.act ▷ M.X ≫ (b.β V.X).inv ≫ tensorπ M V =
      (α_ V.X A M.X).hom ≫ V.X ◁ ((β_ A M.X).hom ≫ M.act) ≫
        (b.β V.X).inv ≫ tensorπ M V := by
  have hV : M.X ◁ V.act ≫ tensorπ M V =
      M.X ◁ (β_ A V.X).inv ≫ (α_ M.X A V.X).inv ≫ M.act ▷ V.X ≫ tensorπ M V := by
    rw [tensorπ_condition M V, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id_assoc]
  have h : (β_ A M.X).hom ≫ M.act = (b.β A).inv ≫ M.act := by
    rw [Iso.eq_inv_comp]
    exact hl
  have n : V.act ▷ M.X ≫ (b.β V.X).inv = (b.β (V.X ⊗ A)).inv ≫ M.X ◁ V.act := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← b.naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have c : V.X ◁ M.act ≫ (b.β V.X).inv = (beforeAction b V.X).inv ≫ M.act ▷ V.X := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have m : b.β (V.X ⊗ A) = (α_ _ _ _).symm ≪≫ whiskerRightIso (b.β V.X) A ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso V.X (b.β A) ≪≫ (α_ _ _ _).symm :=
    Iso.ext (b.monoidal _ _)
  rw [reassoc_of% n, hV, h, whiskerLeft_comp, Category.assoc, reassoc_of% c, m]
  simp only [beforeAction, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]

include hl in
private theorem compatible {g : (M ⊗ V).X ⟶ (V ⊗ M).X}
    (hg : tensorπ M V ≫ g = (b.β V.X).hom ≫ tensorπ V M) :
    (M ⊗ V).act ≫ g = g ▷ A ≫ (V ⊗ M).act := by
  have : Epi (tensorπ M V ▷ A) :=
    inferInstanceAs (Epi ((tensorRight A).map (coequalizer.π _ _)))
  rw [← cancel_epi (tensorπ M V ▷ A), tensorπ_act_assoc, hg, ← comp_whiskerRight_assoc, hg,
    comp_whiskerRight, Category.assoc, tensorπ_act, HalfBraiding.naturality_assoc,
    tensorπ_condition V M, b.monoidal]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, hl]

private def descendedIso : M ⊗ V ≅ V ⊗ M :=
  isoMk
    { hom := tensorDesc ((b.β V.X).hom ≫ tensorπ V M) (balanced b hl hc V)
      inv := tensorDesc ((b.β V.X).inv ≫ tensorπ M V) (balanced_inv b hl hc V)
      hom_inv_id := by
        rw [← cancel_epi (tensorπ M V), tensorπ_desc_assoc, Category.assoc, tensorπ_desc,
          Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (tensorπ V M), tensorπ_desc_assoc, Category.assoc, tensorπ_desc,
          Iso.inv_hom_id_assoc, Category.comp_id] }
    (compatible b hl V (tensorπ_desc _ (balanced b hl hc V)))

@[reassoc]
private theorem tensorπ_descendedIso :
    tensorπ M V ≫ (descendedIso b hl hc V).hom.1 = (b.β V.X).hom ≫ tensorπ V M :=
  tensorπ_desc _ (balanced b hl hc V)

/-- The hexagon descends since the projection onto each relative tensor
product is epic, also after tensoring by the third object. -/
private def descended : HalfBraiding M where
  β := descendedIso b hl hc
  monoidal V W := by
    have : Epi (M.X ◁ tensorπ V W) :=
      inferInstanceAs (Epi ((tensorLeft M.X).map (coequalizer.π _ _)))
    refine hom_ext ((cancel_epi (tensorπ M (V ⊗ W))).1 ((cancel_epi (M.X ◁ tensorπ V W)).1 ?_))
    simp only [comp_val]
    rw [tensorπ_descendedIso, HalfBraiding.naturality_assoc, tensorπ_associator_inv_assoc,
      reassoc_of% (tensorπ_whiskerRight (descendedIso b hl hc V).hom W), ← comp_whiskerRight_assoc,
      tensorπ_descendedIso, comp_whiskerRight, Category.assoc, tensorπ_associator_assoc,
      reassoc_of% (tensorπ_whiskerLeft V (descendedIso b hl hc W).hom), ← whiskerLeft_comp_assoc,
      tensorπ_descendedIso, whiskerLeft_comp, Category.assoc, tensorπ_associator_inv,
      b.monoidal]
    simp only [Category.assoc]
  naturality {V W} f := by
    refine hom_ext ((cancel_epi (tensorπ M V)).1 ?_)
    simp only [comp_val]
    rw [reassoc_of% (tensorπ_whiskerLeft M f), tensorπ_descendedIso,
      HalfBraiding.naturality_assoc, tensorπ_descendedIso_assoc, tensorπ_whiskerRight]

end Descent

open TensorCat.DrinfeldCenter

variable (A) (M : Mods A)

/-- The half-braiding on the underlying module comes from the given
central structure of M, using locality and centrality of the action. -/
def moduleHalf : HalfBraiding ((underlying A).obj M) :=
  descended (M := (underlying A).obj M)
    (show Center P from M.X).2
    (congrArg (forget P).map M.act_local)
    (fun V => halfBraiding_comm M.act V)

@[reassoc]
theorem tensorπ_moduleHalf (V : RightMod A) :
    tensorπ ((underlying A).obj M) V ≫ ((moduleHalf A M).β V).hom.1 =
      (halfBraiding M.X V.X).hom ≫ tensorπ V ((underlying A).obj M) :=
  tensorπ_descendedIso (M := (underlying A).obj M)
    (show Center P from M.X).2
    (congrArg (forget P).map M.act_local)
    (fun U => halfBraiding_comm M.act U) V

private theorem moduleHalf_comm {M N : Mods A} (f : M ⟶ N) (V : RightMod A) :
    (underlying A).map f ▷ V ≫ ((moduleHalf A N).β V).hom =
      ((moduleHalf A M).β V).hom ≫ V ◁ (underlying A).map f := by
  refine RightMod.hom_ext ((cancel_epi (tensorπ ((underlying A).obj M) V)).mp ?_)
  simp only [comp_val]
  rw [reassoc_of% (tensorπ_whiskerRight _ V), tensorπ_moduleHalf,
    tensorπ_moduleHalf_assoc]
  erw [Category.assoc, tensorπ_whiskerLeft]
  exact halfBraiding_comm_assoc f.1 V.X _

/-- Schauenburg's comparison, keeping the underlying right module. -/
def K : Mods A ⥤ DrinfeldCenter (RightMod A) where
  obj M := DrinfeldCenter.mk ((underlying A).obj M) (moduleHalf A M)
  map f := homMk ((underlying A).map f) (moduleHalf_comm A f)
  map_id M := DrinfeldCenter.hom_ext ((underlying A).map_id M)
  map_comp f g := DrinfeldCenter.hom_ext ((underlying A).map_comp f g)

/-- The comparison has exactly the specified crossing on representatives. -/
theorem tensorπ_half (V : RightMod A) :
    tensorπ ((underlying A).obj M) V ≫ (halfBraiding ((K A).obj M) V).hom.1 =
      (halfBraiding M.X V.X).hom ≫ tensorπ V ((underlying A).obj M) :=
  tensorπ_moduleHalf A M V

theorem tensorπ_half_assoc (V : RightMod A) {Z : P}
    (h : (V ⊗ (underlying A).obj M).X ⟶ Z) :
    tensorπ ((underlying A).obj M) V ≫ (halfBraiding ((K A).obj M) V).hom.1 ≫ h =
      (halfBraiding M.X V.X).hom ≫ tensorπ V ((underlying A).obj M) ≫ h :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h) (tensorπ_half A M V)).trans (Category.assoc _ _ _))

end
end PeelingOff.Schauenburg
