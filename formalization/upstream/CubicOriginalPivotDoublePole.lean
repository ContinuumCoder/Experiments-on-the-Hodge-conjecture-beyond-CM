import MumfordUpstream.AffineCartierEquationOnImage
import MumfordUpstream.AlgebraicDoublePoleAffineNumerator
import MumfordUpstream.CubicCompactPivotChart
import MumfordUpstream.CubicWitnessCommonComplexBase
import MumfordUpstream.CubicProjectiveForms

/-! The native exterior numerators of the ordinary double-pole term
on all ten standard affine opens of the compact ambient scheme. -/

namespace MumfordUpstream.CubicCompactPivotChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial KaehlerDifferential
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorCharts
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open MumfordUpstream.CubicWitnessFiniteAffineAmbient (cubicAmbient_structure_eq)
open AlgebraicExteriorModuleSheaf CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective.SpaceChart.MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev Z := cubicAmbientOverComplex
private abbrev c := cubicDivisorToAmbient witnessCoefficients
private abbrev X (p : Fin 5) := affineComplexScheme (PivotRing p)
private abbrev f (b : Bool) (p : Fin 5) := ambientPivotChart b p
private abbrev d (b : Bool) (p : Fin 5) := pivotEquation witnessCoefficients b p

def ambientPivotOver (b : Bool) (p : Fin 5) : X p ⟶ Z :=
  Over.homMk (f b p) (by
    change ambientPivotChart b p ≫ cubicAmbientToComplex = _
    rw [cubicAmbient_structure_eq]
    exact ambientPivotChart_over b p)

instance ambientPivotOver_open (b : Bool) (p : Fin 5) : IsOpenImmersion (ambientPivotOver b p).left :=
  inferInstanceAs (IsOpenImmersion (f b p))

def ambientPivotAffineOpen (b : Bool) (p : Fin 5) : Z.left.affineOpens :=
  ⟨f b p ''ᵁ ⊤,(isAffineOpen_top (Spec (.of (PivotRing p)))).image_of_isOpenImmersion (f b p)⟩

private abbrev e (b : Bool) (p : Fin 5) :=
  ((f b p).appIso ⊤).commRingCatIsoToRingEquiv.trans (Scheme.ΓSpecIso (.of (PivotRing p))).commRingCatIsoToRingEquiv

def originalPivotLocalEquation (b : Bool) (p : Fin 5) : Γ(Z.left,(ambientPivotAffineOpen b p).1) :=
  (e b p).symm (d b p)

theorem originalPivotLocalEquation_kernel (b : Bool) (p : Fin 5) :
    RingHom.ker (c.app (ambientPivotAffineOpen b p).1).hom = Ideal.span {originalPivotLocalEquation b p} :=
  affineCartierEquationOnImage_kernel c (f b p) (d b p) (divisorPivotChart witnessCoefficients b p)
    (divisorPivotChart_isPullback witnessCoefficients b p)

private theorem witnessPivotEquation_ne_zero (b : Bool) (p : Fin 5) : d b p ≠ 0 := by
  let F := cubicChartForm witnessCoefficients b
  let E := chartRingEquiv chartBase p
  have h : E (cubicChartFraction F p) = d b p := by
    change dehomogenizeAt chartBase p (cubicChartFraction F p) = d b p
    rw [cubicChartFraction,dehomogenizeAt_mk]
    rfl
  intro hz
  apply cubicChartFraction_ne_zero F (cubicChartForm_ne_zero witnessCoefficients b) p
  apply E.injective
  rw [map_zero,h,hz]

theorem originalPivotLocalEquation_regular (b : Bool) (p : Fin 5) :
    IsRegular (originalPivotLocalEquation b p) :=
  affineCartierEquationOnImage_regular (f b p) (d b p) (isRegular_iff_ne_zero.mpr (witnessPivotEquation_ne_zero b p))

abbrev PivotCoordinateIndex (p : Fin 5) := Option {j : Fin 5 // j ≠ p}

def pivotCoordinateOrder (p : Fin 5) : Fin 5 ≃ PivotCoordinateIndex p :=
  Equiv.ofBijective (Fin.cases none (fun i => some ⟨p.succAbove i,Fin.succAbove_ne p i⟩)) (by
    constructor
    · apply Fin.cases
      · intro j
        refine Fin.cases (fun _ => rfl) (fun i h => ?_) j
        nomatch h
      · intro i j
        refine Fin.cases (fun h => ?_) (fun k h => ?_) j
        · nomatch h
        · apply congrArg Fin.succ
          exact Fin.succAbove_right_injective (congrArg Subtype.val (Option.some.inj h))
    · rintro (_ | j)
      · exact ⟨0,rfl⟩
      · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq j.property
        exact ⟨i.succ,congrArg some (Subtype.ext hi)⟩)

def ambientPivotPolynomialEquiv (p : Fin 5) : PivotRing p ≃ₐ[ℂ] MvPolynomial (PivotCoordinateIndex p) ℂ :=
  (MvPolynomial.optionEquivRight ℂ {j : Fin 5 // j ≠ p}).symm

private abbrev R (p : Fin 5) := Affine.ExteriorRestrictions.globalCoordinateAlgebra (X p)

def ambientPivotKaehlerBasis (p : Fin 5) : Module.Basis (PivotCoordinateIndex p) (R p) Ω[R p⁄ℂ] :=
  CubicProjectiveForms.transportedPolynomialKaehlerBasis (A := R p)
    ((affineTopSectionAlgEquiv (PivotRing p)).trans (ambientPivotPolynomialEquiv p))

def ambientPivotOrderedKaehlerBasis (p : Fin 5) : Module.Basis (Fin 5) (R p) Ω[R p⁄ℂ] :=
  (ambientPivotKaehlerBasis p).reindex (pivotCoordinateOrder p).symm

/-- Every actual section of the original double-pole module has a
unique native numerator on each of the ten affine charts. -/
def originalPivotDoublePoleNumerator (b : Bool) (p : Fin 5) :=
  letI : IsAffine (X p).left := inferInstanceAs (IsAffine (Spec (.of (PivotRing p))))
  let h : Function.Bijective (nativeExteriorSection Z 5 (ambientPivotAffineOpen b p).1) :=
    nativeExteriorSection_bijective_of_affine_embedding (ambientPivotOver b p) (ambientPivotOrderedKaehlerBasis p) 5
  (ordinaryDoublePoleSectionEquiv (Z := Z) c (ambientPivotAffineOpen b p)
    (originalPivotLocalEquation b p) (originalPivotLocalEquation_kernel b p)
    (originalPivotLocalEquation_regular b p) 5 h).symm

#print axioms originalPivotDoublePoleNumerator

end
end MumfordUpstream.CubicCompactPivotChart
