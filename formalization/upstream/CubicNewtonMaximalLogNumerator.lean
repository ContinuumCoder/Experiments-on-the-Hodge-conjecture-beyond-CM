import MumfordUpstream.CubicNewtonFaceScalarAlgebra
import MumfordUpstream.CubicNewtonCartierEquationsOnFaces
import Mumford.CubicNewtonBoundaryNumeratorLinear
import Mumford.CubicLogObstructionAlgEquiv

/-! The polynomial-chart log numerator is the native log numerator
in the actual section ring of the corresponding maximal Newton open. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev R (a : Fin 29) := ↥Γ(witnessNewtonScheme, openFace (maximalFace a))

local instance newtonMaximalNumeratorComplex (a : Fin 29) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace (maximalFace a)) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace (maximalFace a))

/-- The actual maximal affine open carries the expected polynomial
coordinates over the scalar field of the scheme. -/
def newtonPolynomialSectionRingAlgEquiv (a : Fin 29) : R a ≃ₐ[ℂ] P :=
  (faceSectionAlgEquiv (maximalFace a)).trans {
    actualNewtonChartPolynomialEquiv a with
      commutes' := fun z => by
        change AddMonoidAlgebra.mapDomain (maximalExponentEquiv a)
          (AddMonoidAlgebra.mapDomain (maximalFaceCharacterEquiv a) (AddMonoidAlgebra.single 0 z)) =
          AddMonoidAlgebra.single 0 z
        rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.mapDomain_single, map_zero] }

theorem newtonPolynomialSectionRingAlgEquiv_exceptional (a : Fin 29) :
    newtonPolynomialSectionRingAlgEquiv a (newtonExceptionalSection (maximalFace a) a le_rfl) =
    chartExceptionalEquation a := by
  let E := (faceSectionRingIso (maximalFace a)).commRingCatIsoToRingEquiv
  let p := faceHeightMonomial a exceptionalBoundaryHeight (maximalFace a) le_rfl
  change actualNewtonChartPolynomialEquiv a (E (E.symm p)) = _
  rw [E.apply_symm_apply]
  exact faceHeightMonomial_exceptional a

theorem newtonPolynomialSectionRingAlgEquiv_symm_exceptional (a : Fin 29) :
    (newtonPolynomialSectionRingAlgEquiv a).symm (chartExceptionalEquation a) =
    newtonExceptionalSection (maximalFace a) a le_rfl :=
  (newtonPolynomialSectionRingAlgEquiv a).symm_apply_eq.mpr
    (newtonPolynomialSectionRingAlgEquiv_exceptional a).symm

/-- Polynomial numerator forms and literal section-ring numerator
forms are related by the coordinate algebra equivalence. -/
def newtonLogNumeratorOfPolynomial (q : ℕ) (a : Fin 29)
    (w : logNumeratorLattice (K := ℂ) q (chartExceptionalEquation a)) :
    logNumeratorLattice (K := ℂ) q (newtonExceptionalSection (maximalFace a) a le_rfl) :=
  let e := (newtonPolynomialSectionRingAlgEquiv a).symm
  let x := logNumeratorEquivOfAlgEquiv e q (chartExceptionalEquation a) w
  ⟨x.val, (newtonPolynomialSectionRingAlgEquiv_symm_exceptional a) ▸ x.property⟩

theorem newtonLogNumeratorOfPolynomial_val (q : ℕ) (a : Fin 29)
    (w : logNumeratorLattice (K := ℂ) q (chartExceptionalEquation a)) :
    (newtonLogNumeratorOfPolynomial q a w).val =
    exteriorFormsEquivOfAlgEquiv (newtonPolynomialSectionRingAlgEquiv a).symm q w.val :=
  rfl

/-- The polynomial chart to torus map is the genuine restriction of
structure-sheaf functions, expressed in the original torus coordinates. -/
theorem newtonPolynomialSectionRingAlgEquiv_torus (a : Fin 29) (r : P) :
    nativeLaurentTorusEquiv a (faceScalarToCommonTorus (maximalFace a)
      ((newtonPolynomialSectionRingAlgEquiv a).symm r)) =
    algebraMap P (NewtonChartTorus a) r := by
  let t := (faceSectionRingIso (maximalFace a)).commRingCatIsoToRingEquiv
    ((newtonPolynomialSectionRingAlgEquiv a).symm r)
  let E := AddMonoidAlgebra.mapDomainRingEquiv ℂ (maximalFaceCharacterEquiv a)
  have ht : AddMonoidAlgebra.mapDomain (fun u : faceMonoid a Finset.univ => u.val) (E t) =
      rayRingToLaurent (maximalFace a) t := by
    let inc : faceMonoid a Finset.univ →+ LatticeCharacter :=
      { toFun u := u.val, map_zero' := rfl, map_add' _ _ := rfl }
    change ((AddMonoidAlgebra.mapDomainRingHom ℂ inc).comp
      (AddMonoidAlgebra.mapDomainRingHom ℂ (maximalFaceCharacterEquiv a).toAddMonoidHom)) t = _
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
    rfl
  have hp : chartPolynomialEquiv a (E t) = r :=
    (newtonPolynomialSectionRingAlgEquiv a).apply_symm_apply r
  change nativeLaurentTorusEquiv a (rayRingToLaurent (maximalFace a) t) = _
  simpa only [ht,hp] using nativeLaurentTorusEquiv_chartInclusion a (E t)

#print axioms newtonLogNumeratorOfPolynomial_val
#print axioms newtonPolynomialSectionRingAlgEquiv_torus

end
end Mumford.Cubic.Toric
