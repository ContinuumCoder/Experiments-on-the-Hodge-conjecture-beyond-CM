import MumfordUpstream.CubicFiniteTangentOpen
import MumfordUpstream.CubicFamilyAlgebraicAnalytic
import MumfordUpstream.ProjectiveRationalConnectivityFromAffineOpen
import Mumford.CubicTangentWitness

/-! The tangent parametrization supplies actual rational curves on
any projective compactification of the regular cubic. -/

namespace MumfordUpstream.CubicCompactAffineChart

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open CubicAmbientTopology CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicBaseProjection
open Mumford.Betti Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable (A : CubicCoefficients ℂ)

private abbrev R := CompactAffineRingAt A false
private abbrev Y := cubicFamilyAlgebraicOver A

def finiteCubicChartOver : affineSchemeOver ℂ (R A) ⟶ Y A :=
  Over.homMk (compactCubicAffineOpenAt A false) (by
    change compactCubicAffineOpenAt A false ≫ (cubicDivisorToAmbient A ≫ cubicAmbientProjection ≫
      OAI.PiExponent.ProjectiveLine.structureMap ℂ) = _
    rw [← Category.assoc (cubicDivisorToAmbient A)]
    exact compactCubicAffineOpenAt_over A false)

instance : IsOpenImmersion (finiteCubicChartOver A).left :=
  compactCubicAffineOpenAt_isOpenImmersion A false

private abbrev U : (Spec (.of (R A))).Opens := PrimeSpectrum.basicOpen (finiteTangentOpenEquation A)
private abbrev j := (finiteCubicChartOver A).left

private def tangentCoveredOpen : (Y A).left.Opens :=
  ⟨j A '' (U A : Set (Spec (.of (R A)))),
    (j A).isOpenEmbedding.isOpenMap _ (U A).isOpen⟩

private theorem tangentOpen_character_iff (χ : R A →ₐ[ℂ] ℂ) :
    (affineSchemePointEquiv (R A) χ).underlying ∈ U A ↔ χ (finiteTangentOpenEquation A) ≠ 0 := by
  change finiteTangentOpenEquation A ∉ RingHom.ker χ.toRingHom ↔ _
  rw [RingHom.mem_ker]
  rfl

/-- Nonemptiness of the explicit resultant open suffices for rational
connectedness of the chosen smooth projective model. -/
theorem rationallyConnected_of_finiteCubicTangentOpen [IrreducibleSpace (Y A).left]
    (ha : A.a6.f ≠ 0) (χ₀ : R A →ₐ[ℂ] ℂ) (h₀ : χ₀ (finiteTangentOpenEquation A) ≠ 0)
    (W : Variety) (hOpen : CommonNonemptyOpen W.toOver (Y A)) : RationallyConnected W := by
  let m := tangentParameterDenominator A
  let T := TangentParameterRing A
  let q := affineAlgHomOverSpecEquiv ℂ (R A) T (finiteAffineTangentEvaluation A ha)
  let f := q ≫ finiteCubicChartOver A
  have hx : j A (affineSchemePointEquiv (R A) χ₀).underlying ∈ tangentCoveredOpen A :=
    ⟨_,(tangentOpen_character_iff A χ₀).mpr h₀,rfl⟩
  have hV : tangentCoveredOpen A ≠ ⊥ := by
    intro e
    rw [e] at hx
    exact hx
  apply rationallyConnected_of_affineOpen_commonOpen m W f (tangentCoveredOpen A) hV _ hOpen
  intro y hy
  obtain ⟨v,hv,hvy⟩ : y.underlying ∈ (j A '' (U A : Set (Spec (.of (R A))))) := hy
  obtain ⟨x,hx⟩ : y ∈ range (schemeComplexPoints.map (finiteCubicChartOver A)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion (finiteCubicChartOver A)]
    exact ⟨v,hvy⟩
  have h' : x.underlying = v := (j A).isOpenEmbedding.injective
    ((congrArg schemeComplexPoints.underlying hx).trans hvy.symm)
  obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv (R A)).surjective x
  have hχ : χ (finiteTangentOpenEquation A) ≠ 0 := (tangentOpen_character_iff A χ).mp (h'.symm ▸ hv)
  obtain ⟨ψ,hψ⟩ := finiteAffineTangentEvaluation_hits_open A ha χ hχ
  refine ⟨ψ,?_⟩
  change affineSchemePointEquiv T ψ ≫ q ≫ finiteCubicChartOver A = y
  rw [← Category.assoc,← affineSchemePointEquiv_comap]
  change affineSchemePointEquiv (R A) (ψ.comp (finiteAffineTangentEvaluation A ha)) ≫ finiteCubicChartOver A = y
  rw [hψ]
  exact hx

#print axioms rationallyConnected_of_finiteCubicTangentOpen

open Mumford.CubicPlaneConfiguration

/-- The point at the third intersection certifies a complex point in the
open covered by tangent lines. -/
theorem exists_finiteCubicTangentOpen_character
    (ha : A.a6.f ≠ 0)
    (hb : tangentCoefficientA6 A 1 (tangentBaseF A 1 0) 0 ≠ 0)
    (hc : finiteEquation A 1 0 1 (tangentDirectionF A 1 (tangentBaseF A 1 0) 0 1) 1 1 ≠ 0)
    (hOpen : let v := tangentTestPoint ℂ A
      v 1 ≠ 0 ∧ v 4 ≠ 0 ∧ (tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).coeff 2 ≠ 0 ∧
      tangentResultantOver A A.a6.f⁻¹ (v 0) (v 1) (v 2) (v 3) (v 4) ≠ 0) :
    ∃ χ : R A →ₐ[ℂ] ℂ, χ (finiteTangentOpenEquation A) ≠ 0 := by
  let v := tangentTestPoint ℂ A
  have hv : finiteEquation (A.map (algebraMap ℂ ℂ)) (v 0) 1 (v 1) (v 2) (v 3) (v 4) = 0 := by
    rw [cubicCoefficients_map_self]
    exact tangentTestPoint_onCubic ℂ A ha hb hc
  let χ := finiteAffineCubicEvaluation A v hv
  have hχ : (fun i => χ (finiteCubicCoordinate A i)) = v :=
    funext (finiteAffineCubicEvaluation_coordinate A v hv)
  refine ⟨χ, ?_⟩
  rw [finiteTangentOpenEquation_character]
  change (fun v : Fin 5 → ℂ => v 1 * v 4 *
    (tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).coeff 2 *
      ((tangentIncidencePolynomial A (v 0) (v 1) (v 2) (v 3)).resultant
        (tangentBPolynomial A (v 0) * tangentLeadingPolynomial A (v 0) (v 1) (v 2) (v 3) (v 4))
        2 5)) (fun i => χ (finiteCubicCoordinate A i)) ≠ 0
  rw [hχ]
  obtain ⟨h₁,h₄,hn,hR⟩ := hOpen
  change v 1 * v 4 * _ * _ ≠ 0
  rw [← tangentResultantOver_eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₄) hn) hR

theorem witness_has_finiteCubicTangentOpen_character :
    have A := coefficients (witnessRows ℂ) 8
    ∃ χ : R A →ₐ[ℂ] ℂ, χ (finiteTangentOpenEquation A) ≠ 0 := by
  obtain ⟨ha,hb,hc,hOpen⟩ := witnessTangent_testPoint_usable ℂ
  exact exists_finiteCubicTangentOpen_character _ ha hb hc hOpen

#print axioms witness_has_finiteCubicTangentOpen_character

end
end MumfordUpstream.CubicCompactAffineChart
