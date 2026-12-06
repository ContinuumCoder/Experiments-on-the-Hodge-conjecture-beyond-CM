import MumfordUpstream.CubicBranchCertifiedZariski
import MumfordUpstream.CubicTangentRationalConnectivity
import Mumford.LocalPolynomialQuotients

/-! The tangent chart remains nonempty on a principal neighborhood
of the explicit eight-point configuration. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial
open Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open Mumford.PolynomialQuotientsOn

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev B := {t : CubicBranchParameter // Function.Injective t.points}
private def w : B := ⟨cubicWitnessBranchParameter, Mumford.Cubic.witnessPoint_injective⟩
private abbrev S := localPolynomialQuotientRing (Subtype.val : B → CubicBranchParameter) w
private abbrev e (t : B) : S →+* ℂ := localPolynomialQuotientEval Subtype.val w t
private abbrev C (t : CubicBranchParameter) := coefficients t.rows t.gamma

private def configurationFunctions : ConfigurationChart →+* S :=
  (polynomialQuotientToLocal Subtype.val w).comp
    (liftQuotientEvaluation Subtype.val branchPivotEval
      (branchConfigurationEvaluation_isPolynomialQuotient Subtype.val Subtype.property))

private def A : CubicCoefficients S := universalCubicCoefficients.map configurationFunctions

private theorem coeff_specialize (t : B) : A.map (e t) = C t.val := by
  have h : (e t).comp configurationFunctions = branchPivotEval t := rfl
  have hL (l : LinearCoefficients ConfigurationChart) :
      (l.map configurationFunctions).map (e t) = l.map (branchPivotEval t) := by
    cases l
    rfl
  have hA (a : CubicCoefficients ConfigurationChart) :
      (a.map configurationFunctions).map (e t) = a.map (branchPivotEval t) := by
    cases a
    simp only [CubicCoefficients.map,hL]
    rfl
  exact (hA _).trans (branchConfigurationEvaluation_coefficients t.val t.property)

private theorem coeff_witness : C w.val = coefficients (witnessRows ℂ) 8 := by
  change coefficients (branchPlaneRows (Mumford.Cubic.witnessPoint ℂ)) 8 = _
  rw [branchPlaneRows_witness]

private def Tests (A : CubicCoefficients ℂ) : Prop :=
  let u := tangentBaseF A 1 0
  let d := tangentDirectionF A 1 u 0 1
  let v := tangentTestPoint ℂ A
  A.a6.f ≠ 0 ∧ tangentCoefficientA6 A 1 u 0 ≠ 0 ∧ finiteEquation A 1 0 1 d 1 1 ≠ 0 ∧
    v 1 ≠ 0 ∧ v 4 ≠ 0 ∧ (tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).coeff 2 ≠ 0 ∧
    tangentResultantOver A A.a6.f⁻¹ (v 0) (v 1) (v 2) (v 3) (v 4) ≠ 0

private theorem witness_tests : Tests (C w.val) := by
  rw [coeff_witness]
  exact witnessTangent_testPoint_usable ℂ

private theorem map_linear {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T)
    (l : LinearCoefficients R) (h a b f x : R) :
    g (finiteLinear l h a b f x) = finiteLinear (l.map g) (g h) (g a) (g b) (g f) (g x) := by
  simp only [finiteLinear,LinearCoefficients.map,map_add,map_mul]

private theorem map_quadratic {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T)
    (a : CubicCoefficients R) (h f x b df dx dz : R) :
    g (tangentQuadratic a h f x b df dx dz) =
      tangentQuadratic (a.map g) (g h) (g f) (g x) (g b) (g df) (g dx) (g dz) := by
  simp only [tangentQuadratic,finiteDirection,map_linear,map_zero,map_one,map_add,map_sub,map_mul,map_pow,
    CubicCoefficients.map]

private theorem exists_tangent_test_function :
    ∃ z : S, ∀ t : B, e t z ≠ 0 ↔ Tests (C t.val) := by
  let a := localPolynomialQuotientInv Subtype.val w A.a6.f (by
    change (e w) A.a6.f ≠ 0
    change ((A.map (e w)).a6.f) ≠ 0
    rw [coeff_specialize]
    exact witness_tests.1)
  have ha (t : B) : e t a = (C t.val).a6.f⁻¹ := by
    rw [show e t a = (e t A.a6.f)⁻¹ from rfl]
    change ((A.map (e t)).a6.f)⁻¹ = _
    rw [coeff_specialize]
  let u := -finiteLinear A.a6 1 1 0 0 0 * a
  have hu (t : B) : e t u = tangentBaseF (C t.val) 1 0 := by
    dsimp only [u]
    simp only [map_mul,map_neg,map_linear,ha,map_one,map_zero]
    change -finiteLinear (A.map (e t)).a6 1 1 0 0 0 * (C t.val).a6.f⁻¹ = _
    rw [coeff_specialize,tangentBaseF,div_eq_mul_inv]
  let b₁ := A.lambda * 1 * finiteLinear A.u 1 1 0 u 0 * finiteLinear A.v 1 1 0 u 0
  let b₂ := (A.a5 + A.a5Base * 1) * finiteLinear A.j7 1 1 0 u 0 * finiteLinear A.j8 1 1 0 u 0
  have hb₁ (t : B) : e t b₁ = tangentCoefficientB (C t.val) 1 (tangentBaseF (C t.val) 1 0) 0 := by
    simp only [b₁,map_mul,map_one,map_zero,map_linear,hu]
    change tangentCoefficientB (A.map (e t)) 1 (tangentBaseF (C t.val) 1 0) 0 = _
    rw [coeff_specialize]
  have hb₂ (t : B) : e t b₂ = tangentCoefficientA6 (C t.val) 1 (tangentBaseF (C t.val) 1 0) 0 := by
    simp only [b₂,map_mul,map_add,map_one,map_zero,map_linear,hu]
    change tangentCoefficientA6 (A.map (e t)) 1 (tangentBaseF (C t.val) 1 0) 0 = _
    rw [coeff_specialize]
  let i := localPolynomialQuotientInv Subtype.val w b₂ (by
    change e w b₂ ≠ 0
    rw [hb₂]
    exact witness_tests.2.1)
  let d := (-finiteDirection A.a6 1 1 0 1 - b₁ * i) * a
  have hd (t : B) : e t d = tangentDirectionF (C t.val) 1 (tangentBaseF (C t.val) 1 0) 0 1 := by
    have hi : e t i = (e t b₂)⁻¹ := rfl
    simp only [d,finiteDirection,map_mul,map_sub,map_neg,map_linear,map_one,map_zero,ha,hb₁,hi,hb₂]
    change (-finiteLinear (A.map (e t)).a6 1 0 1 0 1 - _ * _) * _ = _
    rw [coeff_specialize,tangentDirectionF,finiteDirection]
    simp only [div_eq_mul_inv]
  let c := finiteEquation A 1 0 1 d 1 1
  have hc (t : B) : e t c =
      finiteEquation (C t.val) 1 0 1 (tangentDirectionF (C t.val) 1 (tangentBaseF (C t.val) 1 0) 0 1) 1 1 := by
    simp only [c,map_finiteEquation,coeff_specialize,map_one,map_zero,hd]
  let j := localPolynomialQuotientInv Subtype.val w c (by
    change e w c ≠ 0
    rw [hc]
    exact witness_tests.2.2.1)
  let s := -tangentQuadratic A 1 u 0 1 d 1 1 * j
  have hs (t : B) : e t s =
      tangentThirdDisplacement (C t.val) 1 (tangentBaseF (C t.val) 1 0) 0
        (tangentDirectionF (C t.val) 1 (tangentBaseF (C t.val) 1 0) 0 1) 1 1 := by
    have hj : e t j = (e t c)⁻¹ := rfl
    simp only [s,map_mul,map_neg,map_quadratic,coeff_specialize,map_one,map_zero,hu,hd,hj,hc,
      tangentThirdDisplacement,div_eq_mul_inv]
  let f := u+s*d
  let P := tangentIncidencePolynomialOver A a 1 s f s
  let R := tangentResultantOver A a 1 s f s s
  refine ⟨A.a6.f * (b₂ * (c * (s * (s * (P.coeff 2 * R))))), fun t => ?_⟩
  have haf : e t A.a6.f = (C t.val).a6.f := congrArg (fun x : CubicCoefficients ℂ => x.a6.f) (coeff_specialize t)
  have hp : e t (P.coeff 2) =
      (tangentIncidencePolynomial (C t.val) 1 (e t s) (e t f) (e t s)).coeff 2 := by
    rw [← Polynomial.coeff_map]
    simp only [P,map_tangentIncidencePolynomialOver,coeff_specialize,map_one,ha,tangentIncidencePolynomialOver_eq]
  have hr : e t R = tangentResultantOver (C t.val) (C t.val).a6.f⁻¹ 1 (e t s) (e t f) (e t s) (e t s) := by
    simp only [R,map_tangentResultantOver,coeff_specialize,map_one,ha]
  simp only [map_mul,mul_ne_zero_iff,haf,hb₂,hc,hp,hr,f,map_add,map_mul,hu,hs,hd]
  rfl

/-- The test stays defined and nonzero throughout an explicit principal
neighborhood in the original branch parameters. -/
theorem exists_absolute_branchTangent_principalOpen :
    ∃ d : MvPolynomial CubicBranchParameterIndex ℂ, eval cubicWitnessBranchParameter d ≠ 0 ∧
      ∀ t : CubicBranchParameter, eval t d ≠ 0 →
        Function.Injective t.points ∧ (C t).a6.f ≠ 0 ∧
          ∃ χ : CubicCompactAffineChart.CompactAffineRingAt (C t) false →ₐ[ℂ] ℂ,
            χ (CubicCompactAffineChart.finiteTangentOpenEquation (C t)) ≠ 0 := by
  obtain ⟨z,hz⟩ := exists_tangent_test_function
  have hw : z.val w ≠ 0 := (hz w).mpr witness_tests
  obtain ⟨p,hp,hp'⟩ := z.property.exists_nonzero_open hw
  refine ⟨distinctBranchPolynomial * p,?_,fun t ht => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero ((eval_distinctBranchPolynomial_ne_zero_iff _).mpr w.property) hp
  · rw [map_mul,mul_ne_zero_iff] at ht
    have hI := (eval_distinctBranchPolynomial_ne_zero_iff t).mp ht.1
    let q : B := ⟨t,hI⟩
    have h := (hz q).mp (hp' q ht.2)
    obtain ⟨ha,hb,hc,hh⟩ := h
    exact ⟨hI,ha,CubicCompactAffineChart.exists_finiteCubicTangentOpen_character _ ha hb hc hh⟩

#print axioms exists_absolute_branchTangent_principalOpen

end
end MumfordUpstream.CubicAmbientTopology
