import MumfordUpstream.CubicRelativeFrameNormalization
import MumfordUpstream.CubicCertifiedParameterRing
import Mumford.CubicWitnessNewtonStrictScheme

/-! Transversality of one algebraic family of corrected toric equations. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition

noncomputable section

set_option maxHeartbeats 3800000
set_option maxRecDepth 6500

private abbrev R := CertifiedFrameRing

def certifiedRelativeFramedBranch (j : Fin 2) : BranchPolynomial R :=
  equationInFrame (framedCoefficients.map frameToCertified) (frameToCertified ∘ framedCentre j)
    (fun i => frameToCertified ∘ framedAxis j i)

theorem certifiedPolynomial_eq_of_specializations {σ : Type*} {a b : MvPolynomial σ R}
    (h : ∀ q, a.map (certifiedFrameEval q) = b.map (certifiedFrameEval q)) : a = b := by
  apply MvPolynomial.ext
  intro d
  apply certifiedFrameEval_jointly_injective
  intro q
  simpa only [MvPolynomial.coeff_map] using congrArg (fun F : MvPolynomial σ ℂ => F.coeff d) (h q)

/-- One quadratic correction over the certified base works at every
actual specialization, including the fixed witness. -/
theorem exists_certifiedRelativeToricCorrection (j : Fin 2) :
    ∃ D : Fin 4 → BranchPolynomial R, D 3 = 0 ∧ (∀ i, (D i).IsHomogeneous 2) ∧
      let F := X NewtonVariable.z ^ 2 + rename branchToNewton (branchCorrection D (certifiedRelativeFramedBranch j))
      ∀ (q : CertifiedCubicPlaneParameter) (a : Fin 29) (y : Fin 5 → ℂ),
        let f := F.map (certifiedFrameEval q)
        (eval (monomialMap a y) f = extractMonomial a y * eval y (strictPolynomial a f)) ∧
        (monomialMap a y = 0 → eval y (strictPolynomial a f) = 0 →
          ∃ i : Fin 5, y i ≠ 0 ∧ eval y (pderiv i (strictPolynomial a f)) ≠ 0) ∧
        ∀ i ∈ chartExceptionalAxes a, ¬ (X i : MvPolynomial (Fin 5) ℂ) ∣ strictPolynomial a f := by
  let A := framedCoefficients.map frameToCertified
  let p : Fin 5 → R := frameToCertified ∘ framedCentre j
  let v : Fin 4 → Fin 5 → R := fun i => frameToCertified ∘ framedAxis j i
  obtain ⟨κ,hκ⟩ := frameToCertified_cubic_isUnit j
  have hA (q : CertifiedCubicPlaneParameter) : A.map (certifiedFrameEval q) = coefficients q.val.rows q.val.2 := by
    have he : (certifiedFrameEval q).comp frameToCertified = certifiedFramePoint q :=
      RingHom.ext (certifiedFrameEval_frameToCertified q)
    change framedCoefficients.map ((certifiedFrameEval q).comp frameToCertified) = _
    rw [he]
    exact (certifiedFramePoint_geometry q j).1
  have hp (q : CertifiedCubicPlaneParameter) : certifiedFrameEval q ∘ p = actualFramedCenter q.val.rows q.val.2 j := by
    have he : certifiedFrameEval q ∘ p = certifiedFramePoint q ∘ framedCentre j :=
      funext fun _ => certifiedFrameEval_frameToCertified q _
    exact he.trans (certifiedFramePoint_geometry q j).2.1
  have hv (q : CertifiedCubicPlaneParameter) : (fun i => certifiedFrameEval q ∘ v i) =
      (fun i => certifiedFramePoint q ∘ framedAxis j i) :=
    funext fun _ => funext fun _ => certifiedFrameEval_frameToCertified q _
  have hc (q : CertifiedCubicPlaneParameter) : certifiedFrameEval q (κ : R) = actualFramedCubic q.val.rows q.val.2 j := by
    rw [hκ,certifiedFrameEval_frameToCertified]
    exact (certifiedFramePoint_geometry q j).2.2.2
  have hh (q : CertifiedCubicPlaneParameter) :
      (∀ n < 3, frameLineCoefficient (A.map (certifiedFrameEval q))
        (certifiedFrameEval q ∘ p) (fun i => certifiedFrameEval q ∘ v i) n = 0) ∧
      frameLineCoefficient (A.map (certifiedFrameEval q)) (certifiedFrameEval q ∘ p)
        (fun i => certifiedFrameEval q ∘ v i) 3 =
      C (certifiedFrameEval q (κ : R)) * X 0 * X 1 * X 2 := by
    rw [hA,hp,hv,(certifiedFramePoint_geometry q j).2.2.1,hc]
    exact actualFramedTaylor_leading q.val.rows q.val.2 _ _ _ _ j
  have hLow (n : ℕ) (hn : n < 3) : frameLineCoefficient A p v n = 0 := by
    apply certifiedPolynomial_eq_of_specializations
    intro q
    rw [map_zero,frameLineCoefficient_map]
    exact (hh q).1 n hn
  have hThree : frameLineCoefficient A p v 3 = C (κ : R) * X 0 * X 1 * X 2 := by
    apply certifiedPolynomial_eq_of_specializations
    intro q
    rw [frameLineCoefficient_map]
    simpa only [map_mul,map_C,map_X] using (hh q).2
  obtain ⟨D,hD₃,hD,hForm⟩ := exists_relativeFrameCorrection A p v κ hLow hThree
  refine ⟨D,hD₃,hD,?_⟩
  dsimp only
  intro q a y
  obtain ⟨h₀,h₁,hBase,hdet,hOpen⟩ := q.property
  let e := certifiedFrameEval q
  let H := configurationNewtonFaces.map (certifiedFramePoint q)
  obtain ⟨hC,hTests⟩ := H.quarticFaceTests_of_certificate_ne_zero
    ((configurationNewtonFaces.fieldPoint_mem_principalOpen _).mp (certifiedFramePoint_mem_open q)) j
  obtain ⟨G,hG,hE⟩ := hForm e
  dsimp only at hE
  have hκ' : H.cubic j = e (κ : R) :=
    (certifiedFramePoint_geometry q j).2.2.2.trans (hc q).symm
  have hv' : (fun i => e ∘ v i) = actualFramedAxis q.val.rows q.val.2 h₀ h₁ hBase hdet j :=
    (hv q).trans (certifiedFramePoint_geometry q j).2.2.1
  have hδ' : H.constant j = (linePolynomial (A.map e) (e ∘ p) (e ∘ v 3)).coeff 4 := by
    rw [show e ∘ v 3 = actualFramedAxis q.val.rows q.val.2 h₀ h₁ hBase hdet j 3 from congrFun hv' 3,
      show A.map e = _ from hA q,show e ∘ p = _ from hp q]
    exact configurationNewtonFaces_atPoint_constant q.val.rows q.val.2 h₀ h₁ hBase hdet j
  have hQ' : H.quartic j = fun i => nonconstantAxisQuartic (A.map e) (e ∘ p)
      (e ∘ v (branchAxisIndex i).castSucc) (e ∘ v 3) := by
    funext i
    rw [show e ∘ v 3 = actualFramedAxis q.val.rows q.val.2 h₀ h₁ hBase hdet j 3 from congrFun hv' 3,
      show e ∘ v (branchAxisIndex i).castSucc = _ from congrFun hv' (branchAxisIndex i).castSucc,
      show A.map e = _ from hA q, show e ∘ p = _ from hp q]
    have he := configurationNewtonFaces_atPoint_quartic q.val.rows q.val.2 h₀ h₁ hBase hdet j i
    cases i <;> exact he
  have hF : (X NewtonVariable.z ^ 2 + rename branchToNewton
      (branchCorrection D (certifiedRelativeFramedBranch j))).map e =
      normalizedLocalPolynomial (H.cubic j) (H.constant j) (H.quartic j) + G := by
    rw [hκ',hδ',hQ']
    simp only [map_add,map_pow,map_X,map_rename,branchCorrection_map,certifiedRelativeFramedBranch,
      equationInFrame_map]
    exact hE
  rw [hF]
  refine ⟨eval_normalized_eq_extracted_strict (H.cubic j) (H.constant j) (H.quartic j)
    hC hTests G hG a y,?_,?_⟩
  · intro hy hStrict
    exact strictPolynomial_transverse_over_origin (H.cubic j) (H.constant j) (H.quartic j)
      hC hTests G hG a y hy hStrict
  · intro i hi
    exact normalizedStrictPolynomial_not_dvd_exceptional (H.cubic j) (H.constant j) (H.quartic j)
      hC hTests G hG a i (Finset.mem_filter.mp hi).2

#print axioms exists_certifiedRelativeToricCorrection

end
end MumfordUpstream.CubicAmbientTopology
