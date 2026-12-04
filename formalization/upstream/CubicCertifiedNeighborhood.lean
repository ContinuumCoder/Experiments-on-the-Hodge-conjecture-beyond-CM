import MumfordUpstream.CubicWitnessNeighborhood
import Mumford.CubicComplexWitness
import Mathlib.Topology.Sequences

/-! The witness has a neighborhood in the certified complex parameter space
throughout which the projective Jacobian locus is contained in the two sections. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Topology Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

abbrev CubicPlaneParameter := (Fin 4 → Fin 4 → ℂ) × ℂ

def CubicPlaneParameter.rows (q : CubicPlaneParameter) : PlaneRows ℂ := ⟨q.1⟩

def certifiedCubicPlaneParameters : Set CubicPlaneParameter :=
  {q | ∃ (h₀ : q.rows.entries 0 2 ≠ 0) (h₁ : q.rows.entries 1 2 ≠ 0)
      (hA : (coefficients q.rows q.2).a5Base ≠ 0)
      (hdet : sectionChartEvaluation q.rows q.2 h₀ h₁ hA sectionFrameDeterminant ≠ 0),
      NewtonFaceFamily.fieldPoint (framedConfigurationPoint q.rows q.2 h₀ h₁ hA hdet) ∈
        configurationNewtonFaces.principalOpen}

abbrev CertifiedCubicPlaneParameter := ↥certifiedCubicPlaneParameters

def cubicWitnessPlaneParameter : CubicPlaneParameter := ((witnessRows ℂ).entries, 8)

theorem cubicWitnessPlaneParameter_mem_certified : cubicWitnessPlaneParameter ∈ certifiedCubicPlaneParameters :=
  witness_complex_mem_configurationNewtonOpen

private def twoSectionParameters : Set CertifiedCubicPlaneParameter :=
  {q | cubicProjectiveJacobianLocus (coefficients q.val.rows q.val.2) ⊆
    Set.range (movingSectionAmbientPoint q.val.rows q.val.2)}

theorem witness_has_certified_twoSection_neighborhood (hCertified : cubicWitnessPlaneParameter ∈ certifiedCubicPlaneParameters) :
    ∃ U : Set CertifiedCubicPlaneParameter, IsOpen U ∧ ⟨cubicWitnessPlaneParameter, hCertified⟩ ∈ U ∧
      ∀ q ∈ U, cubicProjectiveJacobianLocus (coefficients q.val.rows q.val.2) ⊆
        Set.range (movingSectionAmbientPoint q.val.rows q.val.2) := by
  classical
  let q₀ : CertifiedCubicPlaneParameter := ⟨cubicWitnessPlaneParameter, hCertified⟩
  have hU : twoSectionParameters ∈ 𝓝 q₀ := by
    by_contra h
    have hcl : q₀ ∈ closure twoSectionParametersᶜ := by
      apply mem_closure_iff_frequently.mpr
      change ¬ ∀ᶠ q in 𝓝 q₀, ¬ q ∈ twoSectionParametersᶜ
      intro he
      apply h
      change ∀ᶠ q in 𝓝 q₀, q ∈ twoSectionParameters
      exact he.mono fun _ hq => by simpa only [mem_compl_iff, not_not] using hq
    obtain ⟨u, hu, hu₀⟩ := mem_closure_iff_seq_limit.mp hcl
    let q : Option ℕ → CertifiedCubicPlaneParameter := fun j => j.elim q₀ u
    let P (j : Option ℕ) := (q j).val.rows
    let lamValue (j : Option ℕ) := (q j).val.2
    have hData (j : Option ℕ) := (q j).property
    choose h₀ h₁ hA hdet hOpen using hData
    have ht : Tendsto (fun n => (u n).val) atTop (𝓝 q₀.val) := continuous_subtype_val.continuousAt.tendsto.comp hu₀
    have hP (i j : Fin 4) : Tendsto (fun n => (P (some n)).entries i j) atTop (𝓝 ((P none).entries i j)) := by
      have hc : Continuous (fun a : CubicPlaneParameter => a.1 i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
      exact hc.continuousAt.tendsto.comp ht
    have hLambda : Tendsto (fun n => lamValue (some n)) atTop (𝓝 (lamValue none)) := continuous_snd.continuousAt.tendsto.comp ht
    have hev := eventually_projective_cubicJacobian_subset_sections_at_witness P lamValue h₀ h₁ hA hdet
      hP hLambda hOpen (by rfl) (by rfl)
    obtain ⟨n,hn⟩ := hev.exists
    exact hu n hn
  exact ⟨interior twoSectionParameters, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU,
    fun _ h => interior_subset h⟩

theorem exists_certified_twoSection_neighborhood :
    ∃ U : Set CertifiedCubicPlaneParameter, IsOpen U ∧ U.Nonempty ∧
      ∀ q ∈ U, cubicProjectiveJacobianLocus (coefficients q.val.rows q.val.2) ⊆
        Set.range (movingSectionAmbientPoint q.val.rows q.val.2) := by
  obtain ⟨U, hU, hw, hg⟩ := witness_has_certified_twoSection_neighborhood cubicWitnessPlaneParameter_mem_certified
  exact ⟨U, hU, ⟨_,hw⟩, hg⟩

#print axioms witness_has_certified_twoSection_neighborhood
#print axioms exists_certified_twoSection_neighborhood

end

end MumfordUpstream.CubicAmbientTopology
