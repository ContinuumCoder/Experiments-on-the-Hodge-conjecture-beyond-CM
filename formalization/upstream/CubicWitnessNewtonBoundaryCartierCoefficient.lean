import MumfordUpstream.AffineCartierLogEtalePullback
import MumfordUpstream.CubicWitnessNewtonBoundaryCoefficient

/-! The affine étale comparison identifies the actual boundary
Cartier sheaves with the Newton coefficient modules before cohomology. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev P := MvPolynomial (Fin 5) ℂ

attribute [local instance] newtonPolynomialCoefficientModule

private theorem regular_map_of_flatRingHom {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (t : A) (ht : IsRegular t) : IsRegular (f t) := by
  letI : Algebra A B := f.toAlgebra
  letI : Module.Flat A B := RingHom.flat_algebraMap_iff.mp hf
  exact Mumford.isRegular_algebraMap_of_flat ht

theorem newtonBoundaryEtaleEquation_regular (k : Fin 29) {S : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) :
    IsRegular (v.hom (chartExceptionalEquation k)) := by
  letI : Etale (Spec.map v) := hv
  have hf := (HasRingHomProperty.Spec_iff (P := @Flat) (φ := v)).mp
    (inferInstance : Flat (Spec.map v))
  have h : IsRegular (chartExceptionalEquation k) :=
    isRegular_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i))
  exact regular_map_of_flatRingHom v.hom hf (chartExceptionalEquation k) h

private theorem etaleChartKaehler_free {S : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) :
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    Module.Free S Ω[S⁄ℂ] := by
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra.Etale P S := ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := v)).mp hv).toAlgebra
  let : Module.Free P Ω[P⁄ℂ] := Module.Free.of_basis (mvPolynomialBasis ℂ (Fin 5))
  exact (KaehlerDifferential.isBaseChange_of_formallyEtale ℂ P S).free

/-- The actual étale affine logarithmic four-form module is the
associated sheaf of the pulled-back four-form coefficients. -/
def newtonBoundaryFourCoefficientEtaleCartierIso (k : Fin 29) {S : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    (tilde.functor S).obj (ModuleCat.of S (S ⊗[P] faceFourCoefficientSections (maximalFace k))) ≅
      affineCartierLogModule S 4 (v.hom (chartExceptionalEquation k))
        (newtonBoundaryEtaleEquation_regular k v hv) := by
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let : Module.Free S Ω[S⁄ℂ] := etaleChartKaehler_free v hv
  exact (tilde.functor S).mapIso (newtonBoundaryFourCoefficientEtaleEquiv k v hv).toModuleIso ≪≫
    affineCartierLogNumeratorTildeIso S 4 _ (newtonBoundaryEtaleEquation_regular k v hv)

/-- The same identification for the actual logarithmic volume line. -/
def newtonBoundaryTopCoefficientEtaleCartierIso (k : Fin 29) {S : CommRingCat}
    (v : CommRingCat.of P ⟶ S) (hv : Etale (Spec.map v)) :
    letI : Algebra P S := v.hom.toAlgebra
    letI : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
    (tilde.functor S).obj (ModuleCat.of S (S ⊗[P] faceTopCoefficientSections (maximalFace k))) ≅
      affineCartierLogModule S 5 (v.hom (chartExceptionalEquation k))
        (newtonBoundaryEtaleEquation_regular k v hv) := by
  let : Algebra P S := v.hom.toAlgebra
  let : Algebra ℂ S := (v.hom.comp (algebraMap ℂ P)).toAlgebra
  let : Module.Free S Ω[S⁄ℂ] := etaleChartKaehler_free v hv
  exact (tilde.functor S).mapIso (newtonBoundaryTopCoefficientEtaleEquiv k v hv).toModuleIso ≪≫
    affineCartierLogNumeratorTildeIso S 5 _ (newtonBoundaryEtaleEquation_regular k v hv)

#print axioms newtonBoundaryFourCoefficientEtaleCartierIso
#print axioms newtonBoundaryTopCoefficientEtaleCartierIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
