import MumfordUpstream.CubicBranchRationalCorrections
import MumfordUpstream.CubicBranchRationalEquation
import MumfordUpstream.CubicBranchLineDenominators
import MumfordUpstream.CubicMovingAmbientChart

/-! Polynomial equations on a certified witness line to which the
Newton criterion for Whitney equisingularity applies. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open MumfordUpstream.CubicAnalyticJets

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev lineConfiguration (q : CubicBranchParameter) (s : ℂ) := branchLineFromWitness q s

/-- The polynomial family is a nonvanishing multiple of the original
compact cubic equation pulled back into the moving corrected charts. -/
theorem branchLine_has_Newton_polynomial
    {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (lineConfiguration q s).points ∧
      (lineConfiguration q s).toPlaneParameter ∈ certifiedCubicPlaneParameters)
    (j : Fin 2) :
    ∃ (D : Fin 4 → BranchPolynomial (polynomialQuotientRing (fun s : S => lineConfiguration q s.val)))
      (P : MvPolynomial NewtonVariable (Polynomial ℂ)) (b : Polynomial ℂ),
      D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧ ∀ s : S,
        b.eval s.val ≠ 0 ∧ HasCertifiedCompactNewtonBoundary (P.map (Polynomial.evalRingHom s.val)) ∧
          ∃ (h₀ : (lineConfiguration q s.val).rows.entries 0 2 ≠ 0)
            (h₁ : (lineConfiguration q s.val).rows.entries 1 2 ≠ 0)
            (hA : (coefficients (lineConfiguration q s.val).rows (lineConfiguration q s.val).gamma).a5Base ≠ 0)
            (hdet : sectionChartEvaluation (lineConfiguration q s.val).rows (lineConfiguration q s.val).gamma
              h₀ h₁ hA sectionFrameDeterminant ≠ 0),
            let t := lineConfiguration q s.val
            let e := quotientEvaluation (fun u : S => lineConfiguration q u.val) s
            let L := movingFrameEquiv t.rows t.gamma h₀ h₁ hA hdet j
            ∀ x : Coordinates 5,
              eval (x ∘ newtonAnalyticIndex) (P.map (Polynomial.evalRingHom s.val)) =
                b.eval s.val * cubicAnalyticEquation (coefficients t.rows t.gamma) finiteEChart
                  (movingSectionChart t.rows t.gamma j (L (correctionFive (fun i => (D i).map e) x))) := by
  let a (s : S) := lineConfiguration q s.val
  have hCert (s : S) : (a s).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    (hGood s.val s.property).2
  choose h₀ h₁ hA hdet hOpen using hCert
  obtain ⟨D,hD3,hD,T,hShape⟩ := branchFamily_has_rational_NewtonCorrections a
    (fun s => (hGood s.val s.property).1) h₀ h₁ hA hdet hOpen j
  obtain ⟨E,hEMap⟩ := branchFamily_correctedEquation_over_quotients a
    (fun s => (hGood s.val s.property).1) h₀ h₁ hA hdet j D
  obtain ⟨P,b,hP⟩ := branchLine_clearDenominators q E
  refine ⟨D,P,b,hD3,hD,fun s => ?_⟩
  let e := quotientEvaluation a s
  let H := configurationNewtonAtPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
  have hNZ : H.certificate ≠ 0 := (configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp (hOpen s)
  obtain ⟨hκ,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero hNZ j
  have hE : HasCertifiedCompactNewtonBoundary (E.map e) := by
    rw [hEMap s, (hShape s).2]
    exact normalizedRemainder_has_fixedNewtonBoundary _ _ _ hκ hTests _ (hShape s).1
  have hPoly : HasCertifiedCompactNewtonBoundary (P.map (Polynomial.evalRingHom s.val)) := by
    rw [(hP s).2]
    exact certifiedCompactNewtonBoundary_nonzeroScalar hE (hP s).1
  refine ⟨(hP s).1, hPoly, h₀ s, h₁ s, hA s, hdet s, ?_⟩
  dsimp only
  intro x
  rw [(hP s).2, map_mul, eval_C, hEMap s, cubicAnalyticEquation_on_movingSectionChart,
    unframedMovingEquation_eval_frame, correctionFive_eval_eq]
  congr 1
  simp only [map_add, map_pow, eval_X, eval_rename]
  rw [Function.comp_assoc, newtonAnalyticIndex_comp]
  rfl

#print axioms branchLine_has_Newton_polynomial

end

end MumfordUpstream.CubicAmbientTopology

