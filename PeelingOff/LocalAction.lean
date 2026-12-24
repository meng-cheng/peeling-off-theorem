import Canon.TensorCat.LocalModule.Braided
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Transporting local modules along a braided functor

First apply the functor to the module, then restrict scalars along the
inverse algebra isomorphism. The resulting functor acts on all underlying
objects and morphisms by the original functor.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj MonObj

universe v w u u'

namespace PeelingOff

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u'} [Category.{w} D] [MonoidalCategory D] [BraidedCategory D]
    {A : C} [MonObj A] {B : D} [MonObj B]

namespace LocalAction

/-- Braided monoidal functors preserve the action and locality equations. -/
def image (F : C ⥤ D) [F.Braided] (M : LocalMod A) : LocalMod (F.obj A) where
  X := F.obj M.X
  act := Functor.LaxMonoidal.μ F M.X A ≫ F.map M.act
  act_one := by
    change F.obj M.X ◁ (ε F ≫ F.map η[A]) ≫ _ = _
    rw [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← F.map_comp, M.act_one,
      right_unitality]
  act_mul := by
    change F.obj M.X ◁ (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A]) ≫ _ = _
    rw [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← F.map_comp, M.act_mul,
      F.map_comp, F.map_comp, associativity_inv_assoc, comp_whiskerRight, Category.assoc,
      μ_natural_left_assoc]
  act_local := by
    rw [← Functor.LaxBraided.braided_assoc, ← Functor.LaxBraided.braided_assoc,
      ← F.map_comp, ← F.map_comp, M.act_local]

/-- Restrict the action of a local module along an algebra morphism. -/
def restrict {R : D} [MonObj R] (f : B ⟶ R) [IsMonHom f] (M : LocalMod R) : LocalMod B where
  X := M.X
  act := M.X ◁ f ≫ M.act
  act_one := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, M.act_one]
  act_mul := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, whiskerLeft_comp, Category.assoc, M.act_mul,
      ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom, tensorHom_def_assoc,
      whisker_exchange_assoc, comp_whiskerRight, Category.assoc]
  act_local := by
    rw [← BraidedCategory.braiding_naturality_left_assoc,
      ← BraidedCategory.braiding_naturality_right_assoc, M.act_local]

end LocalAction

variable (F : C ⥤ D) [F.Braided] (i : F.obj A ≅ B) [IsMonHom i.hom]

/-- Transport local right modules by F and identify the image algebra with B. -/
def localLift : LocalMod A ⥤ LocalMod B where
  obj M := LocalAction.restrict i.inv (LocalAction.image F M)
  map {M N} f := ⟨F.map f.1, by
    change (F.obj M.X ◁ i.inv ≫ Functor.LaxMonoidal.μ F M.X A ≫ F.map M.act) ≫ F.map f.1 =
      F.map f.1 ▷ B ≫ F.obj N.X ◁ i.inv ≫ Functor.LaxMonoidal.μ F N.X A ≫ F.map N.act
    rw [Category.assoc, Category.assoc, ← F.map_comp, f.2, F.map_comp,
      ← μ_natural_left_assoc, whisker_exchange_assoc]⟩
  map_id M := LocalMod.hom_ext (F.map_id M.X)
  map_comp f g := LocalMod.hom_ext (F.map_comp f.1 g.1)

instance localLift_faithful [F.Faithful] : (localLift F i).Faithful where
  map_injective {_ _} f g h := LocalMod.hom_ext (F.map_injective
    (congrArg ((LocalMod.forget B).map) h : F.map f.1 = F.map g.1))

instance localLift_full [F.Full] [F.Faithful] : (localLift F i).Full where
  map_surjective {M N} f := by
    let φ : F.obj M.X ⟶ F.obj N.X := f.1
    obtain ⟨g, hg⟩ := F.map_surjective φ
    refine ⟨⟨g, F.map_injective ?_⟩, LocalMod.hom_ext hg⟩
    have h := f.2
    change (F.obj M.X ◁ i.inv ≫ Functor.LaxMonoidal.μ F M.X A ≫ F.map M.act) ≫ φ =
      φ ▷ B ≫ F.obj N.X ◁ i.inv ≫ Functor.LaxMonoidal.μ F N.X A ≫ F.map N.act at h
    rw [← hg, Category.assoc, Category.assoc, ← whisker_exchange_assoc,
      μ_natural_left_assoc, cancel_epi, cancel_epi] at h
    rw [F.map_comp, F.map_comp]
    exact h

/-- The inverse algebra isomorphism identifies the unit of the target
with the image of the source unit. -/
def localLiftUnit [IsCommMonObj A] [IsCommMonObj B] :
    LocalMod.unit B ≅ (localLift F i).obj (LocalMod.unit A) :=
  LocalMod.isoMk i.symm (by
    change μ[B] ≫ i.inv = i.inv ▷ B ≫ F.obj A ◁ i.inv ≫ μ[F.obj A]
    rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc])

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D] [MonoidalPreadditive D]

instance localLift_additive [F.Additive] : (localLift F i).Additive where
  map_add {_ _ f g} := LocalMod.hom_ext (F.map_add (f := f.1) (g := g.1))

instance localLift_linear [Linear ℂ C] [MonoidalLinear ℂ C] [Linear ℂ D] [MonoidalLinear ℂ D]
    [F.Additive] [F.Linear ℂ] : (localLift F i).Linear ℂ where
  map_smul {_ _} f r := LocalMod.hom_ext (F.map_smul r f.1)

end
end PeelingOff
