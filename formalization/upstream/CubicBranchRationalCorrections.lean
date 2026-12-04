import Mumford.PolynomialQuotientRing
import Mumford.CubicFrameCoefficientMaps
import Mumford.CubicMovingNewtonBoundaryCertificate
import MumfordUpstream.CubicBranchCertifiedZariski

/-! The actual two Newton substitutions can be chosen rationally in the
branch parameters with denominators nowhere zero on their domain. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open Mumford.CubicDivisorTransition (CubicCoefficients)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

variable {S : Type*} (a : S → CubicBranchParameter)

private abbrev R := polynomialQuotientRing a

private theorem polynomial_eq_of_quotientEvaluations {ι : Type*} (f g : MvPolynomial ι (R a))
    (h : ∀ s, f.map (quotientEvaluation a s) = g.map (quotientEvaluation a s)) : f = g := by
  apply MvPolynomial.ext
  intro d
  apply Subtype.ext
  funext s
  change quotientEvaluation a s (f.coeff d) = quotientEvaluation a s (g.coeff d)
  rw [← coeff_map, ← coeff_map, h]

private theorem branchToNewton_injective : Function.Injective branchToNewton := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private theorem branchToNewton_z_not_in_range : NewtonVariable.z ∉ Set.range branchToNewton := by
  rintro ⟨i, h⟩
  fin_cases i <;> cases h

private theorem renamed_tail_of_quotientEvaluation (T : BranchPolynomial (R a))
    (hT : ∀ d ∈ T.support, 5 ≤ d.degree) (s : S) :
    ∀ d ∈ ((rename branchToNewton T).map (quotientEvaluation a s)).support,
      d .z = 0 ∧ 5 ≤ ∑ i, d i := by
  intro d hd
  have h : d ∈ (rename branchToNewton T).support := by
    apply mem_support_iff.mpr
    intro hz
    exact (mem_support_iff.mp hd) (by rw [coeff_map, hz, map_zero])
  rw [support_rename_of_injective branchToNewton_injective] at h
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
  exact ⟨Finsupp.mapDomain_of_notMem_range b NewtonVariable.z branchToNewton_z_not_in_range,
    by simpa only [← Finsupp.degree_eq_sum, Finsupp.degree_mapDomain] using hT b hb⟩

/-- One simultaneous choice of both local coordinate corrections works
over any domain of certified ordered branch configurations. -/
theorem branchFamily_has_rational_NewtonCorrections
    (hDist : ∀ s, Function.Injective (a s).points)
    (h₀ : ∀ s, (a s).rows.entries 0 2 ≠ 0)
    (h₁ : ∀ s, (a s).rows.entries 1 2 ≠ 0)
    (hA : ∀ s, (coefficients (a s).rows (a s).gamma).a5Base ≠ 0)
    (hdet : ∀ s, sectionChartEvaluation (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s)
      sectionFrameDeterminant ≠ 0)
    (hOpen : ∀ s, NewtonFaceFamily.fieldPoint (framedConfigurationPoint (a s).rows (a s).gamma
      (h₀ s) (h₁ s) (hA s) (hdet s)) ∈ configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial (R a), D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      ∃ T : MvPolynomial NewtonVariable (R a), ∀ s,
        let e := quotientEvaluation a s
        let H := configurationNewtonAtPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
        (∀ d ∈ (T.map e).support, d .z = 0 ∧ 5 ≤ ∑ i, d i) ∧
        X .z ^ 2 + rename branchToNewton (branchCorrection (fun i => (D i).map e)
          (actualFramedBranchEquation (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s) j)) =
          normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + T.map e := by
  let u (s : S) := framedConfigurationPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
  let e := liftQuotientEvaluation a u
    (framedConfigurationPoint_isPolynomialQuotient a hDist h₀ h₁ hA hdet)
  let A := framedCoefficients.map e
  let p : Fin 5 → R a := e ∘ framedCentre j
  let v : Fin 4 → Fin 5 → R a := fun i => e ∘ framedAxis j i
  let k : R a := e (configurationNewtonFaces.cubic j)
  let H (s : S) := configurationNewtonAtPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
  have hMap (s : S) : (quotientEvaluation a s).comp e = u s := by
    ext b
    rfl
  have hTests (s : S) : (H s).cubic j ≠ 0 ∧ QuarticFaceTests ((H s).constant j) ((H s).quartic j) :=
    (H s).quarticFaceTests_of_certificate_ne_zero
      ((configurationNewtonFaces.fieldPoint_mem_principalOpen (u s)).mp (hOpen s)) j
  have hk (s : S) : quotientEvaluation a s k = (H s).cubic j :=
    quotientEvaluation_lift a u _ s (configurationNewtonFaces.cubic j)
  let κ := quotientUnit a k (fun s => by
    change quotientEvaluation a s k ≠ 0
    rw [hk]; exact (hTests s).1)
  have hA' (s : S) : A.map (quotientEvaluation a s) = coefficients (a s).rows (a s).gamma := by
    rw [← framedConfigurationPoint_coefficients (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)]
    have he (b : FrameChart) : quotientEvaluation a s (e b) = u s b := DFunLike.congr_fun (hMap s) b
    change (framedCoefficients.map e).map (quotientEvaluation a s) = framedCoefficients.map (u s)
    cases framedCoefficients
    simp only [CubicCoefficients.map, Mumford.CubicDivisorTransition.LinearCoefficients.map, he]
  have hp (s : S) : quotientEvaluation a s ∘ p = actualFramedCenter (a s).rows (a s).gamma j := by
    change ((quotientEvaluation a s).comp e) ∘ framedCentre j = _
    rw [hMap]
    exact framedCentre_atPoint _ _ _ _ _ _ _
  have hv (s : S) : (fun i => quotientEvaluation a s ∘ v i) =
      actualFramedAxis (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s) j := by
    funext i
    change ((quotientEvaluation a s).comp e) ∘ framedAxis j i = _
    rw [hMap]
    exact framedAxis_atPoint _ _ _ _ _ _ _ _
  have hCubic (s : S) : quotientEvaluation a s (κ : R a) =
      actualFramedCubic (a s).rows (a s).gamma j :=
    (hk s).trans (configurationNewtonFaces_atPoint_cubic _ _ _ _ _ _ _)
  have hLow (n : ℕ) (hn : n < 3) : frameLineCoefficient A p v n = 0 := by
    apply polynomial_eq_of_quotientEvaluations a
    intro s
    rw [map_zero, frameLineCoefficient_map, hA', hp, hv]
    exact (actualFramedTaylor_leading _ _ _ _ _ _ j).1 n hn
  have hThree : frameLineCoefficient A p v 3 = C (κ : R a) * X 0 * X 1 * X 2 := by
    apply polynomial_eq_of_quotientEvaluations a
    intro s
    rw [frameLineCoefficient_map, hA', hp, hv]
    simp only [map_mul, map_C, map_X, hCubic]
    exact (actualFramedTaylor_leading _ _ _ _ _ _ j).2
  let Q := frameLineCoefficient A p v 4
  let C₃ : BranchPolynomial (R a) := C (κ : R a) * X 0 * X 1 * X 2
  obtain ⟨G, hG, hFrame⟩ := equationInFrame_remainder A p v (κ : R a) hLow hThree
  change equationInFrame A p v = C₃ + Q + G at hFrame
  obtain ⟨D, hD3, hD, hRemove⟩ := quartic_correction_with_higher_terms κ Q
    (frameLineCoefficient_isHomogeneous A p v 4)
  let T := branchCorrection D (equationInFrame A p v) - (C₃ + pureAxisPart Q)
  have hT : ∀ d ∈ T.support, 5 ≤ d.degree := by
    change ∀ d ∈ (branchCorrection D (equationInFrame A p v) - (C₃ + pureAxisPart Q)).support, _
    rw [hFrame]
    exact hRemove G hG
  have hSplit : branchCorrection D (equationInFrame A p v) = C₃ + pureAxisPart Q + T := by
    dsimp only [T]
    abel
  refine ⟨D, hD3, hD, rename branchToNewton T, fun s => ⟨renamed_tail_of_quotientEvaluation a T hT s, ?_⟩⟩
  have hδ : (H s).constant j =
      (linePolynomial (A.map (quotientEvaluation a s)) (quotientEvaluation a s ∘ p)
        ((fun i => quotientEvaluation a s ∘ v i) 3)).coeff 4 := by
    rw [hA', hp, hv]
    exact configurationNewtonFaces_atPoint_constant _ _ _ _ _ _ _
  have hq : (H s).quartic j = fun b =>
      nonconstantAxisQuartic (A.map (quotientEvaluation a s)) (quotientEvaluation a s ∘ p)
        ((fun i => quotientEvaluation a s ∘ v i) (branchAxisIndex b).castSucc)
        ((fun i => quotientEvaluation a s ∘ v i) 3) := by
    rw [hA', hp, hv]
    funext b
    rw [configurationNewtonFaces_atPoint_quartic _ _ _ _ _ _ j b]
    cases b <;> rfl
  change X .z ^ 2 + rename branchToNewton (branchCorrection (fun i => (D i).map (quotientEvaluation a s))
    (equationInFrame (coefficients (a s).rows (a s).gamma) (actualFramedCenter (a s).rows (a s).gamma j)
      (actualFramedAxis (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s) j))) = _
  conv_lhs =>
    rw [← hA', ← hp, ← hv, ← equationInFrame_map, ← branchCorrection_map,
      ← map_rename, hSplit]
  let f := quotientEvaluation a s
  let ψ : BranchPolynomial (R a) →+* MvPolynomial NewtonVariable ℂ :=
    (MvPolynomial.map (σ := NewtonVariable) f).comp (rename branchToNewton).toRingHom
  have hψC (c : R a) : ψ (C c) = C (f c) := by
    change (rename branchToNewton (C c)).map f = _
    rw [rename_C, map_C]
  have hψX (i : Fin 4) : ψ (X i) = X (branchToNewton i) := by
    change (rename branchToNewton (X i)).map f = _
    rw [rename_X, map_X]
  have hψCubic : ψ C₃ = cubicFaceMonomial ((H s).cubic j) := by
    have hc : f (κ : R a) = (H s).cubic j := hk s
    dsimp only [C₃, cubicFaceMonomial]
    rw [ψ.map_mul, ψ.map_mul, ψ.map_mul, hψC, hψX, hψX, hψX, hc]
    rfl
  have hψQuartic : ψ (pureAxisPart Q) =
      C ((H s).constant j) * X .t ^ 4 + ∑ b, axisQuartic b (((H s).quartic j) b) := by
    change (rename branchToNewton (pureAxisPart (frameLineCoefficient A p v 4))).map f = _
    rw [MvPolynomial.map_rename f, pureAxisPart_map, frameLineCoefficient_map,
      pureAxisPart_frame_eq_newton]
    change C _ * X .t ^ 4 + ∑ b, axisQuartic b _ = _
    rw [hδ, hq]
  change X .z ^ 2 + ψ (C₃ + pureAxisPart Q + T) =
    normalizedLocalPolynomial ((H s).cubic j) ((H s).constant j) ((H s).quartic j) + ψ T
  rw [ψ.map_add, ψ.map_add, hψCubic, hψQuartic, normalizedLocalPolynomial]
  abel

#print axioms branchFamily_has_rational_NewtonCorrections

end

end MumfordUpstream.CubicAmbientTopology

