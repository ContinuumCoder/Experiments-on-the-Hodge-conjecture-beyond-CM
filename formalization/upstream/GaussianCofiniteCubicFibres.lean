import Mumford.GaussianCubicBranchPivots
import MumfordUpstream.CubicCofiniteHodgeTransport
import MumfordUpstream.CubicBranchIntegralOpen
import MumfordUpstream.CubicDivisorIntegral
import MumfordUpstream.GaussianCubicOriginalParameter

/-! The certified cubic fibres of the original Gaussian map.
Both the fixed branch restriction and the finitely many omitted values
of the original parameter are chosen from the same polynomial open. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.GaussianCubicInfinityChart
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.CubicWitnessIrreducible
open MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianAuxiliaryCurves
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

abbrev gaussianCubicParameter (p : IncidenceIndex → ℂ) (c : ℂ) : CubicPlaneParameter :=
  ((branchPlaneRows p).entries,c ^ 2)

/-- A property on an absolute principal open holds on the integral actual
Gaussian cubic models outside finitely many parameters on each branch. -/
theorem exists_gaussianCofiniteCubicFibres_of_jointOpen
    (d : MvPolynomial CubicBranchParameterIndex ℂ) (hd : d ≠ 0) (P : CubicPlaneParameter → Prop)
    (hP : ∀ (t : CubicBranchParameter), eval t d ≠ 0 → P t.toPlaneParameter) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t →
      ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let q := gaussianCubicParameter t.points c
        c ≠ 0 ∧ Function.Injective t.points ∧ q ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (cubicCoefficientsAt t.points (c ^ 2)) =
          range (movingSectionAmbientPoint q.rows q.2) ∧
        IsIntegral (cubicDivisorScheme (cubicCoefficientsAt t.points (c ^ 2))) ∧ P q := by
  obtain ⟨e,he,hE⟩ := exists_branchIntegralTwoSection_Newton_principalOpen
  obtain ⟨r,hR⟩ := exists_periodBranchRestriction_of_jointPrincipalOpen (d * e) (mul_ne_zero hd he)
  refine ⟨r,fun t ht => ?_⟩
  obtain ⟨bad,hBad,hOutside⟩ := (hR t ht).2 2 (by decide)
  refine ⟨bad,hBad,fun c hc => ?_⟩
  obtain ⟨hc₀,hProduct⟩ := hOutside c hc
  let u : CubicBranchParameter := Sum.elim t.points (fun _ => c ^ 2)
  change eval u (d * e) ≠ 0 at hProduct
  rw [map_mul,mul_ne_zero_iff] at hProduct
  obtain ⟨hp,hC,hJ,hI⟩ := hE u hProduct.2
  have hZ := cubicDivisorScheme_isIntegral_of_chartQuotients (coefficients u.rows u.gamma)
    (fun b => chartHomogeneousQuotient_isDomain_of_test _ b (hI b))
  exact ⟨hc₀,hp,hC,hJ,hZ,hP u hProduct.1⟩

/-- Hodge-theoretic transport on an absolute open gives integral actual
compact cubic models of the original Gaussian fibres on a cofinite open. -/
theorem exists_gaussianCofiniteCubicFibres
    (d : MvPolynomial CubicBranchParameterIndex ℂ) (hd : d ≠ 0)
    (H : ∀ q, Pure (cubicFamilyIntersectionCohomology q 4) 4)
    (hType : ∀ (t : CubicBranchParameter), eval t d ≠ 0 →
      ∀ x : cubicFamilyIntersectionCohomology t.toPlaneParameter 4,
        cubicFamilyIH4Sign t.toPlaneParameter x = -x → x ∈ (H t.toPlaneParameter).hodgeClasses 2) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t →
      ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let q := gaussianCubicParameter t.points c
        c ≠ 0 ∧ Function.Injective t.points ∧ q ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (cubicCoefficientsAt t.points (c ^ 2)) =
          range (movingSectionAmbientPoint q.rows q.2) ∧
        IsIntegral (cubicDivisorScheme (cubicCoefficientsAt t.points (c ^ 2))) ∧
        (∀ x : cubicFamilyIntersectionCohomology q 4,
          cubicFamilyIH4Sign q x = -x → x ∈ (H q).hodgeClasses 2) :=
  exists_gaussianCofiniteCubicFibres_of_jointOpen d hd
    (fun q => ∀ x, cubicFamilyIH4Sign q x = -x → x ∈ (H q).hodgeClasses 2) hType

/-- The fixed cubic coefficient in the cofinite statement is the one
assigned by the chart of a literal fibre of the original map. -/
theorem exists_gaussianCubicRootParameter (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    ∃ r : RootParameterCharacter, rootOriginalCharacter r puncturedParameterCoordinate = c ∧
      rootCubicParameter r = (gaussianCubicParameter p c).2 := by
  exact exists_rootParameterCharacter_of_ne_zero c hc

#print axioms exists_gaussianCofiniteCubicFibres
#print axioms exists_gaussianCofiniteCubicFibres_of_jointOpen
#print axioms exists_gaussianCubicRootParameter

end
end MumfordUpstream.GaussianCompactCubicChart
