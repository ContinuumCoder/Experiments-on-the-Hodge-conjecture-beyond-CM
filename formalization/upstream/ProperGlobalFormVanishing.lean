import MumfordUpstream.AffineNativeForms
import MumfordUpstream.RationalExteriorDilation

/-! The pullback of an actual global algebraic form to the generic point
of affine space is zero when the map to a proper target is invariant
under doubling of the affine coordinates. -/

namespace MumfordUpstream.ProperGlobalFormVanishing

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open MumfordUpstream.NativeGlobalFormPullback MumfordUpstream.AffineNativeForms
open MumfordUpstream.ProperAffineValuativeLift MumfordUpstream.LocalizedFormNoPoles
open MumfordUpstream.RationalExteriorDilation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

section Local

variable {A L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [UniqueFactorizationMonoid A] [Field L] [Algebra A L] [IsFractionRing A L]
  [Algebra ℂ A] [Algebra ℂ L] [IsScalarTower ℂ A L]

/-- Pull a global algebraic form back to the genuine exterior power of
the differentials of the indicated field. -/
def pullbackToLocalExterior {B : Type} [CommRing B] [Algebra ℂ B] [IsLocalRing B]
    {Y : Over complexBase} (g : affineOver B ⟶ Y) (k : ℕ) :
    FormSection Y (k : ℤ) ⟶ ModuleCat.of ℂ (Forms (CommAlgCat.of ℂ B) k) :=
  formSectionPullback g (k : ℤ) ≫ (specLocalExteriorIso B k).hom

theorem pullbackToLocalExterior_comp {B C : Type} [CommRing B] [CommRing C]
    [Algebra ℂ B] [Algebra ℂ C] [IsLocalRing B] [IsLocalRing C]
    {Y : Over complexBase} (r : B →ₐ[ℂ] C) (g : affineOver B ⟶ Y) (k : ℕ) :
    pullbackToLocalExterior (affineOverMap r ≫ g) k =
      pullbackToLocalExterior g k ≫ ModuleCat.ofHom (formsMap (CommAlgCat.ofHom r) k) := by
  rw [pullbackToLocalExterior, pullbackToLocalExterior, ← formSectionPullback_comp]
  rw [Category.assoc, specLocalExteriorIso_pullback]
  exact (Category.assoc _ _ _).symm

theorem proper_globalForm_regularAtHeightOne {Y : Over complexBase} [IsProper Y.hom]
    (g : affineOver L ⟶ Y) (k : ℕ) (ω : FormSection Y (k : ℤ))
    (P : Ideal A) [P.IsPrime] (hP : P.height = 1) :
    ∃ v : Forms (CommAlgCat.of ℂ (Localization.AtPrime P)) k,
      formsMap (CommAlgCat.ofHom (primeLocalizationToFraction (L := L) P)) k v =
        pullbackToLocalExterior g k ω := by
  obtain ⟨f,hf,hfg⟩ := exists_heightOne_lift Y.hom g.left (Over.w g) P hP
  let F : affineOver (Localization.AtPrime P) ⟶ Y := Over.homMk f hf
  let c := primeLocalizationToFraction (L := L) P
  have h : affineOverMap c ≫ F = g := Over.OverMorphism.ext hfg
  refine ⟨pullbackToLocalExterior F k ω, ?_⟩
  have hcomp := pullbackToLocalExterior_comp c F k
  rw [h] at hcomp
  exact (ConcreteCategory.congr_hom hcomp ω).symm

end Local

section Dilation

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- Every global positive-degree form on a proper complex target pulls
back to zero along a homogeneous degree-zero generic parametrization. -/
theorem proper_globalForm_pullback_eq_zero_of_dilation
    {Y : Over complexBase} [IsProper Y.hom]
    (g : affineOver (FractionRing (MvPolynomial ι ℂ)) ⟶ Y)
    (hg : affineOverMap (fractionDilation ι).hom ≫ g = g)
    (k : ℕ) (hk : 0 < k) (ω : FormSection Y (k : ℤ)) :
    pullbackToLocalExterior g k ω = 0 := by
  have h := pullbackToLocalExterior_comp (fractionDilation ι).hom g k
  rw [hg] at h
  apply fractionForm_eq_zero_of_regular_of_dilation k hk
  · exact (ConcreteCategory.congr_hom h ω).symm
  · intro P _ hP
    exact proper_globalForm_regularAtHeightOne g k ω P hP

end Dilation

#print axioms proper_globalForm_regularAtHeightOne
#print axioms proper_globalForm_pullback_eq_zero_of_dilation

end
end MumfordUpstream.ProperGlobalFormVanishing
