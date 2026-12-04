import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MvPolynomial.Localization
import MumfordUpstream.CubicProjectiveForms

/-! # Absolute Kähler bases on the two types of affine projective charts -/

namespace MumfordUpstream.CubicProjectiveBaseDifferentials

open CategoryTheory MvPolynomial CubicProjectiveForms

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

abbrev affineBase := Polynomial ℂ
abbrev puncturedBase := LaurentPolynomial ℂ
abbrev affineCoordinateRing (I : Type) := MvPolynomial I affineBase
abbrev puncturedCoordinateRing (I : Type) := MvPolynomial I puncturedBase

local instance (I : Type) : IsScalarTower ℂ (affineCoordinateRing I) (puncturedCoordinateRing I) :=
  IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro c
    change C (LaurentPolynomial.C c) = (MvPolynomial.map Polynomial.toLaurent) (C (Polynomial.C c))
    rw [MvPolynomial.map_C, Polynomial.toLaurent_C])

def flattenPolynomial (I : Type) : MvPolynomial (I ⊕ Unit) ℂ ≃ₐ[ℂ] affineCoordinateRing I :=
  (MvPolynomial.sumAlgEquiv ℂ I Unit).trans (MvPolynomial.mapAlgEquiv I (MvPolynomial.uniqueAlgEquiv ℂ Unit))

@[simp] theorem flattenPolynomial_vertical (I : Type) (j : I) :
    flattenPolynomial I (X (.inl j)) = X j := by
  simp [flattenPolynomial, MvPolynomial.sumAlgEquiv_X_inl]

@[simp] theorem flattenPolynomial_base (I : Type) :
    flattenPolynomial I (X (.inr ())) = C Polynomial.X := by
  simp [flattenPolynomial, MvPolynomial.sumAlgEquiv_X_inr]

/-- The base direction and the vertical coordinate directions form the
absolute Kähler basis over the entire affine base. -/
def affineAbsoluteBasis (I : Type) [Fintype I] [DecidableEq I] :
    Module.Basis (I ⊕ Unit) (affineCoordinateRing I) Ω[affineCoordinateRing I⁄ℂ] :=
  transportedPolynomialKaehlerBasis (A := CommAlgCat.of ℂ (affineCoordinateRing I)) (flattenPolynomial I).symm

theorem affineAbsoluteBasis_apply (I : Type) [Fintype I] [DecidableEq I] (j : I ⊕ Unit) :
    affineAbsoluteBasis I j = KaehlerDifferential.D ℂ (affineCoordinateRing I) (flattenPolynomial I (X j)) :=
  transportedPolynomialKaehlerBasis_apply (A := CommAlgCat.of ℂ (affineCoordinateRing I)) (flattenPolynomial I).symm j

private abbrev basePowers (I : Type) :=
  (Submonoid.powers (Polynomial.X : affineBase)).map (C (σ := I))

local instance (I : Type) : IsLocalization (basePowers I) (puncturedCoordinateRing I) :=
  MvPolynomial.isLocalization (Submonoid.powers (Polynomial.X : affineBase)) puncturedBase

private def restrictDifferentials (I : Type) :
    Ω[affineCoordinateRing I⁄ℂ] →ₗ[affineCoordinateRing I] Ω[puncturedCoordinateRing I⁄ℂ] :=
  KaehlerDifferential.map ℂ ℂ (affineCoordinateRing I) (puncturedCoordinateRing I)

local instance (I : Type) : IsLocalizedModule (basePowers I) (restrictDifferentials I) :=
  KaehlerDifferential.isLocalizedModule_map ℂ (affineCoordinateRing I) (puncturedCoordinateRing I) (basePowers I)

/-- Localization in the base variable preserves the actual differential basis. -/
def puncturedAbsoluteBasis (I : Type) [Fintype I] [DecidableEq I] :
    Module.Basis (I ⊕ Unit) (puncturedCoordinateRing I) Ω[puncturedCoordinateRing I⁄ℂ] :=
  (affineAbsoluteBasis I).ofIsLocalizedModule (puncturedCoordinateRing I) (basePowers I) (restrictDifferentials I)

theorem puncturedAbsoluteBasis_apply (I : Type) [Fintype I] [DecidableEq I] (j : I ⊕ Unit) :
    puncturedAbsoluteBasis I j =
      KaehlerDifferential.D ℂ (puncturedCoordinateRing I)
        ((MvPolynomial.map Polynomial.toLaurent) (flattenPolynomial I (X j))) := by
  rw [puncturedAbsoluteBasis, Module.Basis.ofIsLocalizedModule_apply, affineAbsoluteBasis_apply,
    restrictDifferentials, KaehlerDifferential.map_D]
  rfl

theorem puncturedAbsoluteBasis_vertical (I : Type) [Fintype I] [DecidableEq I] (j : I) :
    puncturedAbsoluteBasis I (.inl j) = KaehlerDifferential.D ℂ (puncturedCoordinateRing I) (X j) := by
  rw [puncturedAbsoluteBasis_apply, flattenPolynomial_vertical, MvPolynomial.map_X]

theorem puncturedAbsoluteBasis_base (I : Type) [Fintype I] [DecidableEq I] :
    puncturedAbsoluteBasis I (.inr ()) =
      KaehlerDifferential.D ℂ (puncturedCoordinateRing I) (C (LaurentPolynomial.T 1)) := by
  rw [puncturedAbsoluteBasis_apply, flattenPolynomial_base, MvPolynomial.map_C, Polynomial.toLaurent_X]

#print axioms affineAbsoluteBasis_apply
#print axioms puncturedAbsoluteBasis_vertical
#print axioms puncturedAbsoluteBasis_base

end

end MumfordUpstream.CubicProjectiveBaseDifferentials
