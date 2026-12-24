import Canon.Lemmas.ModularExtension.Relative.Reconstruction
import Canon.Lemmas.TensorCat.WittGroup.CondensationFPdim
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom

/-!
# Absorption by the diagonal algebra

In the order of factors used by Canon, the object sent to the free module
functor is `T.obj (𝟙, X)`. We keep the forward functor explicit so that
transport through the center can use its tensorator and its unit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u₁ u₂ u₃

namespace PeelingOff

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
    [IsFusion ℂ B]
    {C : Type u₂} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion ℂ C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P]
    [MonoidalLinear ℂ P] [IsFusion ℂ P]
    (j : B ⥤ C) [j.Braided] [j.Additive] [j.Linear ℂ] [j.Full]
    (T : RevBraided B × C ⥤ P) [T.Monoidal]
    [hT : Fact (IsDeligneProduct ℂ T)] [Fact (IsProdBraided T)]

omit [j.Full] in
/-- The dimension comparison for free induction, without nondegeneracy of P. -/
theorem absorption_dimension [IsFusion ℂ (ProjMod (canonicalAlgebra (𝟭 B) j T))] :
    FPdimCat ℂ (ProjMod (canonicalAlgebra (𝟭 B) j T)) = FPdimCat ℂ C := by
  have h := ProjMod.FPdimCat_mul_FPdim ℂ (A := canonicalAlgebra (𝟭 B) j T)
  rw [canonicalAlgebra.FPdim_eq (𝟭 B) j T, hT.out.FPdimCat_eq_mul] at h
  exact mul_right_cancel₀ (ne_of_gt (FPdimCat_pos ℂ B))
    (h.trans (mul_comm (FPdimCat ℂ B) (FPdimCat ℂ C)))

/-- The composite of the second inclusion and free induction is an equivalence.
The calculation of its Hom spaces uses the identity embedding in the first factor.
Essential surjectivity follows by comparing Frobenius–Perron dimensions. -/
theorem absorption :
    (sndFunctor T ⋙ ProjMod.free (canonicalAlgebra (𝟭 B) j T)).IsEquivalence := by
  have := hT.out.additive_sndFunctor
  have := hT.out.linear_sndFunctor
  have := canonicalAlgebra.full_sndFunctor_comp_free (𝟭 B) j T
  have := canonicalAlgebra.faithful_sndFunctor_comp_free (𝟭 B) j T
  have := ProjMod.isFusion ℂ (canonicalAlgebra.isCondensable (𝟭 B) j T)
  have := essSurj_of_FPdimCat_le ℂ
    (sndFunctor T ⋙ ProjMod.free (canonicalAlgebra (𝟭 B) j T)) (absorption_dimension j T).le
  exact {}

/-- Free induction with the inverse crossing is a linear tensor functor. -/
theorem absorption_tensor :
    IsTensorFunctor ℂ (sndFunctor T ⋙ ProjMod.free (canonicalAlgebra (𝟭 B) j T)) := by
  have := hT.out.additive_sndFunctor
  have := hT.out.linear_sndFunctor
  have := absorption j T
  exact IsTensorFunctor.of_isEquivalence _

/-- The specific equivalence whose forward direction is free induction. -/
noncomputable def absorptionEquivalence :
    C ≌ ProjMod (canonicalAlgebra (𝟭 B) j T) := by
  have := absorption j T
  exact (sndFunctor T ⋙ ProjMod.free (canonicalAlgebra (𝟭 B) j T)).asEquivalence

set_option backward.isDefEq.respectTransparency false in
/-- The inverse inherits its tensor structure by adjunction, with monoidal unit
and counit for the chosen equivalence. -/
theorem absorption_isMonoidal :
    let E := absorptionEquivalence j T
    letI : E.functor.Monoidal :=
      show (sndFunctor T ⋙ ProjMod.free (canonicalAlgebra (𝟭 B) j T)).Monoidal from inferInstance
    letI := E.inverseMonoidal
    E.IsMonoidal := inferInstance

end PeelingOff
