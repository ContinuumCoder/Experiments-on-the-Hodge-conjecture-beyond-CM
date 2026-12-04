import Mumford.CubicWitnessNewtonStrictScheme
import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement

/-! Equations and the exceptional complement on the actual polynomial
charts of the Newton modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Give the actual maximal toric affine open its polynomial coordinates. -/
def witnessNewtonPolynomialChart (a : Fin 29) :
    Spec (.of (MvPolynomial (Fin 5) ℂ)) ⟶ witnessNewtonScheme :=
  Spec.map (CommRingCat.ofHom (actualNewtonChartPolynomialEquiv a).toRingHom) ≫
    witnessNewtonFaceOpen (maximalFace a)

instance witnessNewtonPolynomialChart_open (a : Fin 29) :
    IsOpenImmersion (witnessNewtonPolynomialChart a) := by
  let E := Scheme.Spec.mapIso (actualNewtonChartPolynomialEquiv a).toCommRingCatIso.op
  change IsOpenImmersion (E.hom ≫ witnessNewtonFaceOpen (maximalFace a))
  infer_instance

private theorem polynomialChartBaseRing_eq (a : Fin 29) :
    (actualNewtonChartPolynomialEquiv a).toRingHom.comp (ambientRingToFace (maximalFace a)) =
      chartToNewtonBaseRing a := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have h := DFunLike.congr_fun (witnessNewtonPolynomialPullback_eq_actual a) (C r)
    rw [witnessNewtonPolynomialPullback, eval₂Hom_C] at h
    change C r = actualNewtonChartPolynomialEquiv a
      (ambientRingToFace (maximalFace a) (rename variableIndex (C r))) at h
    rw [rename_C] at h
    change actualNewtonChartPolynomialEquiv a (ambientRingToFace (maximalFace a) (C r)) =
      chartPolynomialEquiv a (chartPullbackRing a Finset.univ (C r))
    rw [← h]
    change C r = AddMonoidAlgebra.mapDomain (maximalExponentEquiv a)
      (AddMonoidAlgebra.mapDomain (positiveCharacterInFace a Finset.univ) (AddMonoidAlgebra.single 0 r))
    rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.mapDomain_single, map_zero]
    rfl
  · intro i
    change actualNewtonChartPolynomialEquiv a (ambientRingToFace (maximalFace a) (X i)) =
      chartPolynomialEquiv a (chartPullbackRing a Finset.univ (X i))
    rw [actualNewtonChartPolynomialEquiv_ambient_X, chartPullbackRing_X]

theorem witnessNewtonPolynomialChart_toAmbient (a : Fin 29) :
    witnessNewtonPolynomialChart a ≫ witnessNewtonToAmbient =
      Spec.map (CommRingCat.ofHom (chartToNewtonBaseRing a)) := by
  rw [witnessNewtonPolynomialChart, Category.assoc, witnessNewtonToAmbient_chart]
  change Spec.map (CommRingCat.ofHom (actualNewtonChartPolynomialEquiv a).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (ambientRingToFace (maximalFace a))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, polynomialChartBaseRing_eq]

theorem witnessNewtonPolynomialChart_structure (a : Fin 29) :
    (witnessNewtonPolynomialChart a ≫ witnessNewtonToAmbient) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))) := by
  rw [witnessNewtonPolynomialChart_toAmbient, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change chartToNewtonBaseRing a (C r) = C r
  change AddMonoidAlgebra.mapDomain (maximalExponentEquiv a)
    (AddMonoidAlgebra.mapDomain (positiveCharacterInFace a Finset.univ) (AddMonoidAlgebra.single 0 r)) = C r
  rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.mapDomain_single, map_zero]
  rfl

theorem witnessNewtonPolynomialChart_outside (a : Fin 29) :
    (witnessNewtonPolynomialChart a ≫ witnessNewtonToAmbient) ⁻¹ᵁ affineCenterComplement ampleMonomialIdeal =
      PrimeSpectrum.basicOpen (chartExceptionalEquation a) := by
  rw [witnessNewtonPolynomialChart_toAmbient]
  ext p
  change (¬ ampleMonomialIdeal ≤ p.asIdeal.comap (chartToNewtonBaseRing a)) ↔
    chartExceptionalEquation a ∉ p.asIdeal
  rw [← Ideal.map_le_iff_le_comap, ← p.isPrime.radical_le_iff, newtonChart_reducedAmpleCenter_eq,
    Ideal.span_singleton_le_iff_mem]

theorem witnessNewtonPolynomialChart_pullback_equation (a : Fin 29) (P : MvPolynomial NewtonVariable ℂ) :
    chartToNewtonBaseRing a (rename variableIndex P) = witnessNewtonPolynomialPullback a P := by
  rw [← polynomialChartBaseRing_eq]
  exact (DFunLike.congr_fun (witnessNewtonPolynomialPullback_eq_actual a) P).symm

/-- The image of the original equation off the exceptional boundary is
the strict polynomial as a closed subscheme of the polynomial chart. -/
theorem witnessNewtonPolynomialChart_strictKernel
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) (a : Fin 29) :
    let F := normalizedLocalPolynomial κ δ f + G
    (hypersurfaceOpenInAmbient (witnessNewtonPolynomialPullback a F) (chartExceptionalEquation a)).ker =
      (hypersurfaceInAmbient (strictPolynomial a F)).ker := by
  let F := normalizedLocalPolynomial κ δ f + G
  let p := strictPolynomial a F
  let t := chartExceptionalEquation a
  change (hypersurfaceOpenInAmbient (witnessNewtonPolynomialPullback a F) t).ker =
    (hypersurfaceInAmbient p).ker
  rw [show witnessNewtonPolynomialPullback a F = monomial (minPower a) 1 * p from
    witnessNewtonPolynomialPullback_factor κ δ f hκ ht G hG a]
  obtain ⟨n, hn⟩ := extractedMonomial_dvd_boundaryPower a
  exact (hypersurfaceOpenInAmbient_factor_ker p _ t n hn).trans (hypersurfaceOpenInAmbient_ker _ _
    (normalizedStrictPolynomial_exceptional_regular κ δ f hκ ht G hG a))

#print axioms witnessNewtonPolynomialChart_toAmbient
#print axioms witnessNewtonPolynomialChart_structure
#print axioms witnessNewtonPolynomialChart_outside
#print axioms witnessNewtonPolynomialChart_pullback_equation
#print axioms witnessNewtonPolynomialChart_strictKernel

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
