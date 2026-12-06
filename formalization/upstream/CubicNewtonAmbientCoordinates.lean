import MumfordUpstream.CubicWitnessAmbientSet
import MumfordUpstream.CubicAmbientCoordinateChanges
import MumfordUpstream.AnalyticPartialChartShrink

/-! The Newton coordinates are actual smooth charts in the fixed
ambient manifold of the cubic family. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Function
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open scoped Manifold ContDiff

noncomputable section

private abbrev A := (𝓘(ℝ,ℂ)).prod 𝓘(ℝ,AmbientModel)
private abbrev N := NewtonVariable → ℂ

private def reindexNewton : (Coordinates 5) ≃L[ℂ] N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x ∘ newtonAnalyticIndex
      invFun := fun x => x ∘ newtonAnalyticIndex.symm
      left_inv := fun x => funext fun _ => by simp [Function.comp_apply]
      right_inv := fun x => funext fun _ => by simp [Function.comp_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

set_option maxHeartbeats 3700000 in
theorem exists_cubicNewtonAmbientCoordinates
    {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter) (j : Fin 2)
    (K : RelativeCubicNewtonChart q S j) (s : S) :
    ∃ c : OpenPartialHomeomorph (ℂ × N) (ℂ × CompactAmbient),
      (s.val,0) ∈ c.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ × N) A 2 c c.source ∧
      ContMDiffOn A 𝓘(ℝ,ℂ × N) 2 c.symm c.target ∧
      (∀ z ∈ c.source, z.1 ∈ S ∧ (c z).1 = z.1 ∧
        (c z ∈ cubicWitnessAmbientSet q S ↔ parameterPolynomialEquation K.equation z = 0)) ∧
      ∀ t : S, (t.val,0) ∈ c.source → c (t.val,0) = (t.val,sectionPoint q t j) := by
  obtain ⟨U,hU,hUeq,hUa⟩ := K.inverse s
  have hUa' : AnalyticAt ℂ (U.symm : ℂ × Coordinates 5 → ℂ × Coordinates 5) (U (s.val,0)) := by
    rw [show U (s.val,0) = (s.val,K.coordinate (s.val,0)) from congrFun hUeq _]
    exact hUa
  have hUf : AnalyticAt ℂ (U : ℂ × Coordinates 5 → ℂ × Coordinates 5) (s.val,0) := by
    rw [hUeq]
    exact (analyticAt_fst (p := (s.val,(0 : Coordinates 5)))).prod (K.analytic s 0)
  obtain ⟨D,hD,hxD,hD₁,hD₂⟩ := exists_smooth_restriction_of_analytic_chart U hU hUf hUa'
  let V := U.restrOpen D hD
  let V' := V.restrOpen (Prod.fst ⁻¹' S) (hS.preimage continuous_fst)
  let L := (ContinuousLinearEquiv.refl ℂ ℂ).prodCongr reindexNewton.symm
  let B := L.toHomeomorph.toOpenPartialHomeomorph
  let C := B.trans V'
  let a := relativeAmbientRealChart finiteEChart witnessAffineToAmbientModel
  let c := C.trans a
  have hSrc : V'.source ⊆ V.source := fun z hz => hz.1
  have hTgt : V'.target ⊆ V.target := by
    intro z hz
    have hm := V.map_source (hSrc (V'.map_target hz))
    change V' (V'.symm z) ∈ V.target at hm
    rwa [V'.right_inv hz] at hm
  have hV₀ : (s.val,0) ∈ V'.source := ⟨hxD,s.property⟩
  have hC₀ : (s.val,0) ∈ C.source := by
    refine ⟨mem_univ _,?_⟩
    have hEq : B (s.val,0) = (s.val,0) := by
      change (s.val,reindexNewton.symm 0) = (s.val,0)
      rw [map_zero]
    change B (s.val,0) ∈ V'.source
    rwa [hEq]
  have hcSource (z : ℂ × N) : z ∈ c.source ↔ z ∈ C.source := by
    change z ∈ (C.trans a).source ↔ _
    rw [OpenPartialHomeomorph.trans_source]
    simp [a,relativeAmbientRealChart_source]
  have hL : ContDiff ℝ 2 (B : ℂ × N → ℂ × Coordinates 5) :=
    L.contDiff.restrict_scalars ℝ
  have hLi : ContDiff ℝ 2 (B.symm : ℂ × Coordinates 5 → ℂ × N) :=
    L.symm.contDiff.restrict_scalars ℝ
  have hc1 : ContDiffOn ℝ 2 (C : ℂ × N → ℂ × Coordinates 5) C.source :=
    (hD₁.mono hSrc).comp hL.contDiffOn (fun z hz => hz.2)
  have hc2 : ContDiffOn ℝ 2 (C.symm : ℂ × Coordinates 5 → ℂ × N) C.target :=
    hLi.comp_contDiffOn ((hD₂.mono hTgt).mono (fun z hz => hz.1))
  have hcValue (z : ℂ × N) : c z =
      (z.1,ambientChartParametrization finiteEChart
        (witnessAffineToAmbientModel (K.coordinate (z.1,reindexNewton.symm z.2)))) := by
    change a (U (z.1,reindexNewton.symm z.2)) = _
    rw [show U (z.1,reindexNewton.symm z.2) = _ from congrFun hUeq _,relativeAmbientRealChart_apply]
  refine ⟨c,(hcSource _).mpr hC₀,
    relativeAmbientRealChart_change_contMDiffOn finiteEChart witnessAffineToAmbientModel C 2 hc1,
    relativeAmbientRealChart_change_symm_contMDiffOn finiteEChart witnessAffineToAmbientModel C 2 hc2,?_,?_⟩
  · intro z hz
    have hzV : B z ∈ V'.source := ((hcSource z).mp hz).2
    have hzs : z.1 ∈ S := hzV.2
    have hY := K.equation_zero_iff (⟨z.1,hzs⟩ : S) (reindexNewton.symm z.2)
    refine ⟨hzs,by simp only [hcValue],?_⟩
    rw [hcValue]
    change (z.1 ∈ S ∧ ambientChartParametrization finiteEChart
      (witnessAffineToAmbientModel (K.coordinate (z.1,reindexNewton.symm z.2))) ∈ _) ↔
      MvPolynomial.eval z.2 (K.equation.map (Polynomial.evalRingHom z.1)) = 0
    rw [and_iff_right hzs]
    rw [show (reindexNewton.symm z.2) ∘ newtonAnalyticIndex = z.2
      from reindexNewton.apply_symm_apply z.2] at hY
    exact hY.symm
  · intro t ht
    rw [hcValue,map_zero,K.center]
    exact Prod.ext rfl (by simp [sectionPoint,movingSectionAmbientPoint,movingSectionChart])

#print axioms exists_cubicNewtonAmbientCoordinates

end
end MumfordUpstream.CubicAmbientTopology
