import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra

/-!
# Transport of the canonical algebra

A monoidal isomorphism between two realizations of the pairing functor
identifies the images of the diagonal algebras. The isomorphism on the
coend is computed on each summand. Naturality extends this formula to the
canonical maps for arbitrary dual pairs, including tensor products and the unit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open TensorCat TensorCat.CanonicalAlgebra
open scoped CategoryTheory.Obj

namespace PeelingOff

noncomputable section

namespace AlgebraTransport

variable {B P Q D : Type*} [Category* B]
    [Category* P] [Preadditive P] [Category* Q] [Preadditive Q] [Category* D] [Preadditive D]
    {E : B × B ⥤ Q} {K : B × B ⥤ P}
    {ι : Type*} [Fintype ι] (X X' : ι → B)
    [HasBiproduct (summand E X X')] [HasBiproduct (summand K X X')]
    (F : Q ⥤ D) [F.Additive] (G : P ⥤ D) [G.Additive]

/-- Map the coend by taking the given transformation on each summand. -/
def lift (e : E ⋙ F ⟶ K ⋙ G) :
    F.obj (coendObj E X X') ⟶ G.obj (coendObj K X X') :=
  ∑ i, F.map (prj E X X' i) ≫ e.app (X' i, X i) ≫ G.map (inj K X X' i)

omit [G.Additive] in
@[reassoc]
theorem inj_lift (e : E ⋙ F ⟶ K ⋙ G) (i : ι) :
    F.map (inj E X X' i) ≫ lift X X' F G e =
      e.app (X' i, X i) ≫ G.map (inj K X X' i) :=
  map_inj_desc (E := E) (X := X) X' F
    (fun a => e.app (X' a, X a) ≫ G.map (inj K X X' a)) i

theorem lift_inv (e : E ⋙ F ≅ K ⋙ G) :
    lift X X' F G e.hom ≫ lift X X' G F e.inv = 𝟙 _ := by
  refine map_coendObj_hom_ext X' F fun i => ?_
  rw [inj_lift_assoc, inj_lift, Iso.hom_inv_id_app_assoc, Category.comp_id]

/-- The induced isomorphism of coend objects. -/
def iso (e : E ⋙ F ≅ K ⋙ G) :
    F.obj (coendObj E X X') ≅ G.obj (coendObj K X X') where
  hom := lift X X' F G e.hom
  inv := lift X X' G F e.inv
  hom_inv_id := lift_inv X X' F G e
  inv_hom_id := lift_inv X X' G F e.symm

variable [MonoidalCategory D] [MonoidalPreadditive D]

/-- Restriction along the tensor products of the mapped summands detects equality. -/
theorem tensor_ext {W : D}
    {f g : F.obj (coendObj E X X') ⊗ F.obj (coendObj E X X') ⟶ W}
    (hfg : ∀ i j, (F.map (inj E X X' i) ⊗ₘ F.map (inj E X X' j)) ≫ f =
      (F.map (inj E X X' i) ⊗ₘ F.map (inj E X X' j)) ≫ g) : f = g := by
  refine map_coendObj_hom_ext X' (F ⋙ tensorLeft (F.obj (coendObj E X X'))) fun j => ?_
  refine map_coendObj_hom_ext X' (F ⋙ tensorRight (F.obj (E.obj (X' j, X j)))) fun i => ?_
  have := hfg i j
  simp only [tensorHom_def, Category.assoc] at this
  exact this

variable [MonoidalCategory B] [Preadditive B] [Linear ℂ B]
    [∀ i, ExactPairing (X i) (X' i)]

omit [MonoidalCategory D] [MonoidalPreadditive D] in
/-- The map also intertwines the coend morphisms of arbitrary dual pairs. -/
theorem iota_lift (e : E ⋙ F ⟶ K ⋙ G)
    (h : CenterInduction.IsSplitSemisimple ℂ X) (Z Z' : B) [ExactPairing Z Z'] :
    F.map (iota E X' h Z Z') ≫ lift X X' F G e =
      e.app (Z', Z) ≫ G.map (iota K X' h Z Z') := by
  unfold iota iotaOf
  rw [F.map_sum, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.map_comp, Category.assoc, inj_lift, G.map_comp]
  exact e.naturality_assoc (Prod.mkHom _ _) _

variable [MonoidalCategory Q] [MonoidalCategory P]
    [E.Monoidal] [K.Monoidal] [F.Monoidal] [G.Monoidal]
    (e : E ⋙ F ⟶ K ⋙ G) [e.IsMonoidal] (h : CenterInduction.IsSplitSemisimple ℂ X)

omit [MonoidalPreadditive D] in
theorem lift_one :
    (ε F ≫ F.map (one E X' h)) ≫ lift X X' F G e = ε G ≫ G.map (one K X' h) := by
  have he := NatTrans.IsMonoidal.unit (τ := e)
  rw [comp_ε, comp_ε] at he
  rw [one, one, F.map_comp, G.map_comp, Category.assoc, Category.assoc, iota_lift]
  simpa only [Category.assoc] using! congrArg
    (fun a => a ≫ G.map (iota K X' h (𝟙_ B) (𝟙_ B))) he

variable [BraidedCategory B]

omit [MonoidalPreadditive D] in
theorem lift_mulIota (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W'] :
    μ F (E.obj (Z', Z)) (E.obj (W', W)) ≫ F.map (mulIota E X' h Z Z' W W') ≫ lift X X' F G e =
      (e.app (Z', Z) ⊗ₘ e.app (W', W)) ≫ μ G (K.obj (Z', Z)) (K.obj (W', W)) ≫
        G.map (mulIota K X' h Z Z' W W') := by
  have he := NatTrans.IsMonoidal.tensor (τ := e) (Z', Z) (W', W)
  rw [comp_μ, comp_μ] at he
  have hn : F.map (emap E (𝟙 (Z' ⊗ W')) (β_ Z W).hom) ≫ e.app (Z' ⊗ W', W ⊗ Z) =
      e.app ((Z', Z) ⊗ (W', W)) ≫ G.map (emap K (𝟙 (Z' ⊗ W')) (β_ Z W).hom) :=
    e.naturality (Prod.mkHom (𝟙 (Z' ⊗ W')) (β_ Z W).hom)
  simp only [mulIota, F.map_comp, G.map_comp, Category.assoc]
  rw [iota_lift, reassoc_of% hn]
  simpa only [Category.assoc] using congrArg
    (fun a => a ≫ G.map (emap K (𝟙 (Z' ⊗ W')) (β_ Z W).hom) ≫
      G.map (iota K X' h (W ⊗ Z) (Z' ⊗ W'))) he

variable [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    [MonoidalPreadditive P] [MonoidalPreadditive Q] [Linear ℂ P] [Linear ℂ Q]

theorem lift_mul (hE : IsBilinear E ℂ) (hK : IsBilinear K ℂ) :
    (μ F _ _ ≫ F.map (mul E X' h)) ≫ lift X X' F G e =
      (lift X X' F G e ⊗ₘ lift X X' F G e) ≫ μ G _ _ ≫ G.map (mul K X' h) := by
  refine tensor_ext X X' F fun i j => ?_
  rw [Category.assoc, μ_natural_assoc, ← F.map_comp_assoc,
    ← iota_family X' hE h i, ← iota_family X' hE h j, iota_tensorHom_iota_mul X' hE h,
    tensorHom_comp_tensorHom_assoc, iota_lift, iota_lift, ← tensorHom_comp_tensorHom,
    Category.assoc, μ_natural_assoc, ← G.map_comp, iota_tensorHom_iota_mul X' hK h]
  exact lift_mulIota X X' F G e h _ _ _ _

end AlgebraTransport

universe v u₀ u₁ u₂ u₃ u₄ u₅ u₆

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

/-- The diagonal algebra is preserved by additive monoidal functors whose
restrictions to the two-variable pairing functors are monoidally isomorphic. -/
theorem canonicalAlgebra_iso
    {B : Type u₀} [Category* B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {N₁ : Type u₁} [Category.{v} N₁] [Preadditive N₁] [Linear ℂ N₁]
    [MonoidalCategory N₁] [BraidedCategory N₁]
    {N₂ : Type u₂} [Category.{v} N₂] [Preadditive N₂] [Linear ℂ N₂]
    [MonoidalCategory N₂] [BraidedCategory N₂]
    {M₁ : Type u₃} [Category.{v} M₁] [Preadditive M₁] [Linear ℂ M₁]
    [MonoidalCategory M₁] [BraidedCategory M₁]
    {M₂ : Type u₄} [Category.{v} M₂] [Preadditive M₂] [Linear ℂ M₂]
    [MonoidalCategory M₂] [BraidedCategory M₂]
    {Q : Type u₅} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [HasFiniteBiproducts Q]
    {P : Type u₆} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [MonoidalPreadditive P] [HasFiniteBiproducts P]
    {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
    (ι₁ : B ⥤ N₁) [ι₁.Braided] [ι₁.Additive] [ι₁.Linear ℂ]
    (ι₂ : B ⥤ N₂) [ι₂.Braided] [ι₂.Additive] [ι₂.Linear ℂ]
    (T : RevBraided N₁ × N₂ ⥤ Q) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)]
    (κ₁ : B ⥤ M₁) [κ₁.Braided] [κ₁.Additive] [κ₁.Linear ℂ]
    (κ₂ : B ⥤ M₂) [κ₂.Braided] [κ₂.Additive] [κ₂.Linear ℂ]
    (S : RevBraided M₁ × M₂ ⥤ P) [S.Monoidal] [hS : Fact (IsDeligneProduct ℂ S)]
    (F : Q ⥤ D) [F.Additive] [F.Monoidal] (G : P ⥤ D) [G.Additive] [G.Monoidal]
    (e : pairFunctor ι₁ ι₂ T ⋙ F ≅ pairFunctor κ₁ κ₂ S ⋙ G) [e.hom.IsMonoidal] :
    ∃ i : F.obj (canonicalAlgebra ι₁ ι₂ T) ≅ G.obj (canonicalAlgebra κ₁ κ₂ S), IsMonHom i.hom := by
  let X := fun c : SimpleClass B => c.out
  let X' := fun c : SimpleClass B => (c.out)ᘁ
  have h : CenterInduction.IsSplitSemisimple ℂ X := isSplitSemisimple_out ℂ inferInstance
  refine ⟨AlgebraTransport.iso X X' F G e, ?_⟩
  exact ⟨AlgebraTransport.lift_one X X' F G e.hom h,
    AlgebraTransport.lift_mul X X' F G e.hom h
      (isBilinear_pairFunctor ι₁ ι₂ hT.out) (isBilinear_pairFunctor κ₁ κ₂ hS.out)⟩

end

end PeelingOff
