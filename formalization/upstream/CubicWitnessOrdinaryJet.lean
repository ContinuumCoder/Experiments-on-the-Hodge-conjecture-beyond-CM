import MumfordUpstream.CubicWitnessCorrectedPoleRelative
import MumfordUpstream.CubicWitnessPoleDifferentialQuotient

/-! Vanishing of the actual ordinary ambient stalk forces the first
jet of an odd global double pole to vanish at the same witness point. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Filter Metric MvPolynomial Opposite Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open scoped Topology

noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Z := (ambientComplement : Set ambientTop)
private abbrev P := relativeCohomologyPresheaf C ambientTop Z 6

private theorem exists_chart_zero_of_witness_germ_zero (j : Fin 2) (w : WitnessGlobalDoublePoleForms)
    (hw : compactRelativeComplexPointGerm j 6 (witnessIntegratedDoublePoleClass w) = 0) :
    ∃ V : Opens AmbientModel, witnessPointInPoleChart j ∈ V ∧
      chartHolomorphicTopClass finiteEChart V (witnessDoublePoleChartForm finiteEChart V w) = 0 := by
  let T := witnessIntegratedDoublePoleClass w
  let s := compactWitnessAmbientSingularPoint j
  let y := (relativeCohomologyPresheafTopIso C ambientTop Z 6).inv T
  have hh : P.germ ⊤ s (by trivial) y = P.germ ⊤ s (by trivial) 0 := hw.trans (map_zero _).symm
  obtain ⟨W,hW,i,i',hEq⟩ := P.germ_eq s (by trivial) (by trivial) y 0 hh
  have h0 : P.map i.op y = 0 := hEq.trans (map_zero _)
  have hi : i = homOfLE (le_top : W ≤ ⊤) := Subsingleton.elim _ _
  rw [hi] at h0
  have hres := ConcreteCategory.congr_hom (relativeTopIso_inv_restrict W 6) T
  change P.map (homOfLE (le_top : W ≤ ⊤)).op y =
    relativeSingularCohomologyMap C W.inclusion' (fun _ hx => hx) 6 T at hres
  have hW0 : relativeSingularCohomologyMap C W.inclusion' (fun _ hx => hx) 6
      (witnessIntegratedDoublePoleClass w) = 0 := hres.symm.trans h0
  let V := chartPreimageOpen finiteEChart W
  have hs : witnessPointInPoleChart j ∈ V := by
    change ambientChartParametrization finiteEChart (witnessPointInPoleChart j) ∈ W
    rwa [← witnessPointInPoleChart_eq j]
  let g : TopCat.of V ⟶ TopCat.of W := TopCat.ofHom ⟨fun x => ⟨ambientChartParametrization finiteEChart x.val,x.property⟩,
    ((ambientChartParametrization_isOpenEmbedding finiteEChart).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : MapsTo g (relativeOpenSubspace (affineComplement finiteEChart : Set (TopCat.of AmbientModel)) V)
      (relativeOpenSubspace Z W) := by
    intro x hx
    exact chartPairInclusion_mapsTo finiteEChart V hx
  have hcomp : g ≫ W.inclusion' = chartPairInclusion finiteEChart V := by
    apply TopCat.ext
    intro x
    rfl
  refine ⟨V,hs,?_⟩
  rw [← witnessIntegratedDoublePoleClass_chartRestriction]
  have hm : relativeSingularCohomologyMap C (chartPairInclusion finiteEChart V)
      (chartPairInclusion_mapsTo finiteEChart V) 6 =
    relativeSingularCohomologyMap C W.inclusion' (fun _ hx => hx) 6 ≫ relativeSingularCohomologyMap C g hg 6 := by
    rw [relativeSingularCohomologyMap_comp]
    generalize_proofs p q
    cases hcomp
    rfl
  rw [hm,ConcreteCategory.comp_apply]
  exact (congrArg (fun x => relativeSingularCohomologyMap C g hg 6 x) hW0).trans (map_zero _)

private theorem exists_radius_witnessCorrectedChart_maps
    (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
    (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
    (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) (hD : ∀ i, (D i).IsHomogeneous 2)
    (V : Opens AmbientModel) (hV : witnessPointInPoleChart j ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : AmbientModel, sphereBoxCoordinateToNewton x ∈ ball 0 ε →
      witnessCorrectedChart h₀ h₁ hA hdet j D x ∈ V := by
  let f := witnessCorrectedChart h₀ h₁ hA hdet j D
  have he : f 0 = witnessPointInPoleChart j := by
    change witnessCorrectedChart h₀ h₁ hA hdet j D 0 = witnessPointInPoleChart j
    rw [witnessCorrectedChart_zero h₀ h₁ hA hdet j D hD,witnessCenter_eq]
    fin_cases j <;> rfl
  have hU : f ⁻¹' (V : Set AmbientModel) ∈ 𝓝 (0 : AmbientModel) := by
    apply (V.isOpen.preimage (witnessCorrectedChart_contDiff h₀ h₁ hA hdet j D).continuous).mem_nhds
    change f 0 ∈ V
    rwa [he]
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,hε,fun x hx => hsub ?_⟩
  rw [mem_ball_zero_iff,pi_norm_lt_iff hε] at hx ⊢
  intro i
  fin_cases i
  · exact hx .t
  · exact hx .q
  · exact hx .p
  · exact hx .z
  · exact hx .r

/-- The local jet implication for the actual odd global pole, obtained
by pullback to the same normalized polynomial used to construct the cubes. -/
theorem witnessOddPole_jetIdeal_of_ordinaryGerm_zero (j : Fin 2) (w : WitnessGlobalDoublePoleForms)
    (hw : globalPoleSign 5 2 singularSupport singularSupport_sign w = -w)
    (hGerm : compactRelativeComplexPointGerm j 6 (witnessIntegratedDoublePoleClass w) = 0) :
    actualPoleNumeratorGerm singularSupport w (actualFramedCenter (witnessRows ℂ) 8 j) ∈ analyticPointIdeal := by
  obtain ⟨h₀,h₁,hA,hdet,D,hD₀,hD,hDetected⟩ := witness_doublePole_branchJet_germ_ne_zero j
  obtain ⟨N,hN⟩ := actualOddDoublePoleNumerator_exists singularSupport singularSupport_sign w hw
  obtain ⟨V,hV,hRel⟩ := exists_chart_zero_of_witness_germ_zero j w hGerm
  obtain ⟨ε,hε,hεV⟩ := exists_radius_witnessCorrectedChart_maps h₀ h₁ hA hdet j D hD V hV
  let a := actualFramedCenter (witnessRows ℂ) 8 j
  let A := witnessOddAffineNumerator N a
  let M := witnessCorrectedPoleNumerator h₀ h₁ hA hdet j D N
  let F := witnessCorrectedEquation h₀ h₁ hA hdet j D
  have hAeq : polynomialGerm 5 A = actualPoleNumeratorGerm singularSupport w a :=
    (witnessOddAffineNumerator_germ N a).trans (actualPoleNumeratorGerm_eq singularSupport w N hN a).symm
  have hA₀ : eval (0 : AmbientModel) A = 0 := by
    rw [← polynomialGerm_value,hAeq,← mem_originIdeal]
    dsimp only [a]
    rw [witnessCenter_eq]
    fin_cases j
    · exact actualPoleNumeratorGerm_mem_originIdeal w witnessAffinePoint0 (by simp [witnessAffineSingularPoints])
    · exact actualPoleNumeratorGerm_mem_originIdeal w witnessAffinePoint1 (by simp [witnessAffineSingularPoints])
  have hZ : sphereBoxDoublePoleRelativeBettiClass F M ε = 0 := by
    rw [← witnessCorrectedPole_relativePullback h₀ h₁ hA hdet j D ε V hεV w N hN,hRel,map_zero]
  by_contra hJet
  have hA' : polynomialGerm 5 A ∉ analyticPointIdeal := hAeq.symm ▸ hJet
  obtain ⟨hM₀,hM⟩ := correctedFinitePoleNumerator_branchJet (witnessRows ℂ) 8 h₀ h₁ hA hdet j D hD A hA₀ hA'
  have hc : witnessCorrectedVolumeFactor / (150 : ℂ)^2 ≠ 0 :=
    div_ne_zero witnessCorrectedVolumeFactor_ne_zero (by norm_num)
  have hM₀' : M.coeff 0 = 0 := by
    change (MvPolynomial.C (witnessCorrectedVolumeFactor / (150 : ℂ)^2) *
      correctedFinitePoleNumerator (witnessRows ℂ) 8 h₀ h₁ hA hdet j D A).coeff 0 = 0
    rw [coeff_C_mul,hM₀,mul_zero]
  have hm' : M.coeff (Finsupp.single .t 1) ≠ 0 ∨ ∃ b : NewtonAxis, M.coeff (Finsupp.single b.coordinate 1) ≠ 0 := by
    rcases hM with h|⟨b,h⟩
    · exact Or.inl (by simpa [M,witnessCorrectedPoleNumerator,coeff_C_mul] using mul_ne_zero hc h)
    · exact Or.inr ⟨b,by simpa [M,witnessCorrectedPoleNumerator,coeff_C_mul] using mul_ne_zero hc h⟩
  apply hDetected ε hε M hM₀' hm'
  change sphereBoxDoublePoleRelativeGerm F M ε hε = 0
  rw [sphereBoxDoublePoleRelativeGerm,hZ,map_zero]

#print axioms witnessOddPole_jetIdeal_of_ordinaryGerm_zero

end
end MumfordUpstream.CubicAmbientTopology
