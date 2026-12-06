import MumfordUpstream.CubicWitnessLineProper
import Mathlib.RingTheory.Localization.Away.Basic

/-! All coefficients in the compact cubic over a certified line
come from one localization of the parameter polynomial ring. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open Mumford.CubicDivisorTransition (CubicCoefficients LinearCoefficients)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev CubicParameterRing (d : Polynomial ℂ) := Localization.Away d

def cubicParameterEval (d : Polynomial ℂ) (s : ℂ) (hs : d.eval s ≠ 0) :
    CubicParameterRing d →+* ℂ :=
  IsLocalization.Away.lift (g := Polynomial.evalRingHom s) d (isUnit_iff_ne_zero.mpr hs)

private theorem cubicParameterEval_algebraMap (d p : Polynomial ℂ) (s : ℂ) (hs : d.eval s ≠ 0) :
    cubicParameterEval d s hs (algebraMap _ _ p) = p.eval s :=
  IsLocalization.Away.lift_eq d _ p

private theorem cubicParameterEval_mk (d p : Polynomial ℂ) (s : ℂ) (hs : d.eval s ≠ 0) :
    cubicParameterEval d s hs (IsLocalization.mk' (CubicParameterRing d) p
      (⟨d,Submonoid.mem_powers d⟩ : Submonoid.powers d)) = p.eval s / d.eval s := by
  apply (eq_div_iff hs).mpr
  let a : Submonoid.powers d := ⟨d,Submonoid.mem_powers d⟩
  have h := congrArg (cubicParameterEval d s hs) (IsLocalization.mk'_spec (CubicParameterRing d) p a)
  simpa only [map_mul,cubicParameterEval_algebraMap,a] using h

/-- Clearing a single denominator for all 33 coefficients constructs
the genuine tuple over an affine open of the algebraic parameter line. -/
theorem branchLine_coefficients_over_parameterRing
    {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters) :
    ∃ (d : Polynomial ℂ) (A : CubicCoefficients (CubicParameterRing d)),
      ∀ s : S, ∃ h : d.eval s.val ≠ 0, A.map (cubicParameterEval d s.val h) =
        coefficients (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma := by
  let a (s : S) := branchLineFromWitness q s.val
  have hCert (s : S) : (a s).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    (hGood s.val s.property).2
  choose h₀ h₁ hA hdet _hOpen using hCert
  let u (s : S) := framedConfigurationPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
  let f (i : CubicCoefficientIndex) : polynomialQuotientRing a :=
    ⟨fun s => u s (coefficientCoordinates framedCoefficients i),
      framedConfigurationPoint_isPolynomialQuotient a (fun s => (hGood s.val s.property).1) h₀ h₁ hA hdet _⟩
  have hEq (i : CubicCoefficientIndex) (s : S) :
      (f i).val s = cubicCoefficientCoordinates (coefficients (a s).rows (a s).gamma) i := by
    change u s (coefficientCoordinates framedCoefficients i) = coefficientCoordinates
      (coefficients (a s).rows (a s).gamma) i
    rw [← coefficientCoordinates_map, framedConfigurationPoint_coefficients _ _ _ _ _ _]
  choose p b hpb using fun i => branchLine_polynomialQuotient q (f i)
  let d : Polynomial ℂ := ∏ i, b i
  let N (i : CubicCoefficientIndex) : Polynomial ℂ := p i * ∏ j ∈ Finset.univ.erase i, b j
  let B (i : CubicCoefficientIndex) : CubicParameterRing d :=
    IsLocalization.mk' _ (N i) (⟨d,Submonoid.mem_powers d⟩ : Submonoid.powers d)
  refine ⟨d,cubicCoefficientTuple B,fun s => ?_⟩
  have hd : d.eval s.val ≠ 0 := by
    simpa only [d, Polynomial.eval_prod] using Finset.prod_ne_zero_iff.mpr (fun i _ => (hpb i s).1)
  have hB (i : CubicCoefficientIndex) :
      cubicParameterEval d s.val hd (B i) = cubicCoefficientCoordinates (coefficients (a s).rows (a s).gamma) i := by
    dsimp only [B]
    rw [cubicParameterEval_mk, ← hEq i s, (hpb i s).2]
    apply (div_eq_div_iff hd (hpb i s).1).mpr
    have he : d.eval s.val =
        (b i).eval s.val * ∏ j ∈ Finset.univ.erase i, (b j).eval s.val := by
      unfold d
      rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),Polynomial.eval_mul,Polynomial.eval_prod]
    dsimp only [N]
    rw [he,Polynomial.eval_mul,Polynomial.eval_prod]
    ring
  refine ⟨hd,?_⟩
  have hMap : (cubicCoefficientTuple B).map (cubicParameterEval d s.val hd) =
      cubicCoefficientTuple (fun i => cubicParameterEval d s.val hd (B i)) := rfl
  rw [hMap,funext hB,cubicCoefficientTuple_coordinates]

#print axioms branchLine_coefficients_over_parameterRing

end
end MumfordUpstream.CubicAmbientTopology
