import MumfordUpstream.CubicAnalyticCharts
import MumfordUpstream.CubicHomogeneousSign
import MumfordUpstream.CubicGlobalPoleExt

/-! # The first jets of the actual global odd double-pole forms -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Filter TopologicalSpace
open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open scoped Topology

noncomputable section

private def witnessHomogeneousCoordinates (x : WitnessAffineCoordinates) : ℂ × Fibre :=
  (x 0, ![1, x 1, x 2, x 3, x 4])

private theorem witnessHomogeneousCoordinates_lift (x : WitnessAffineCoordinates) :
    homogeneousChartLift 0 (witnessHomogeneousCoordinates x) = witnessAffineToAmbientModel x := by
  unfold homogeneousChartLift witnessAffineToAmbientModel
  apply congrArg (modelToPatch 0).symm
  funext j
  obtain ⟨j, hj⟩ := j
  fin_cases j
  · rfl
  · exact False.elim (hj rfl)
  · change x 1 / 1 = x 1
    exact div_one _
  · change x 2 / 1 = x 2
    exact div_one _
  · change x 3 / 1 = x 3
    exact div_one _
  · change x 4 / 1 = x 4
    exact div_one _

/-- The germ of the scalar numerator of an actual form in the common chart
`e = 1`, translated to the selected affine point. -/
def actualPoleNumeratorGerm (S : Set CompactAmbient) (form : GloballyRepresentedPoleForms 5 2 S)
    (a : WitnessAffineCoordinates) : OriginGerm 5 :=
  ofFunction 0 (fun t => globalChartNumeratorValue finiteEChart 5 2 S form (normalizedPatchFrame 0)
    (witnessAffineToAmbientModel (a + t))) isOpen_univ (mem_univ _) (by
    apply Differentiable.differentiableOn
    apply (globalChartNumeratorValue_contDiff finiteEChart 5 2 S form (normalizedPatchFrame 0)).differentiable
      (by simp) |>.comp
    exact witnessAffineToAmbientModel.differentiable.comp ((differentiable_const a).add differentiable_id))

/-- The polynomial homogeneous description gives the actual scalar
numerator at every point of the finite chart. -/
theorem actualPoleNumeratorValue_eq (S : Set CompactAmbient) (form : GloballyRepresentedPoleForms 5 2 S)
    (N : OddNumerator ℂ)
    (hN : ∀ h w, (actualDoublePoleNumeratorCharts S form).finite (h, w) =
      w 0 * N.A.eval h + w 3 * N.B.eval h + w 1 * N.C.eval h + w 2 * N.D.eval h)
    (x : WitnessAffineCoordinates) :
    globalChartNumeratorValue finiteEChart 5 2 S form (normalizedPatchFrame 0) (witnessAffineToAmbientModel x) =
      (N.numerator (x 3) (x 1) (x 2)).eval (x 0) := by
  have hp : (witnessHomogeneousCoordinates x).2 0 ≠ 0 := one_ne_zero
  have h := gluedHomogeneousNumerator_eq_chart false S form (witnessHomogeneousCoordinates x) 0 hp
  change (actualDoublePoleNumeratorCharts S form).finite (x 0, (witnessHomogeneousCoordinates x).2) = _ at h
  rw [hN, numeratorOnHomogeneousChart, witnessHomogeneousCoordinates_lift] at h
  simpa [witnessHomogeneousCoordinates, OddNumerator.numerator, finiteEChart] using h.symm

theorem actualPoleNumeratorGerm_eq (S : Set CompactAmbient) (form : GloballyRepresentedPoleForms 5 2 S)
    (N : OddNumerator ℂ)
    (hN : ∀ h w, (actualDoublePoleNumeratorCharts S form).finite (h, w) =
      w 0 * N.A.eval h + w 3 * N.B.eval h + w 1 * N.C.eval h + w 2 * N.D.eval h)
    (a : WitnessAffineCoordinates) :
    actualPoleNumeratorGerm S form a = analyticNumerator N (a 0) (a 3) (a 1) (a 2) := by
  apply Subtype.ext
  rw [analyticNumerator_germ]
  change ((fun t : Coordinates 5 => globalChartNumeratorValue finiteEChart 5 2 S form
    (normalizedPatchFrame 0) (witnessAffineToAmbientModel (a + t))) : Germ (𝓝 (0 : Coordinates 5)) ℂ) = _
  apply congrArg (fun g : Coordinates 5 → ℂ => (g : Germ (𝓝 (0 : Coordinates 5)) ℂ))
  funext t
  exact actualPoleNumeratorValue_eq S form N hN (a+t)

private theorem gluedHomogeneousNumerator_infinity_eq_zero (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S)
    (h : gluedHomogeneousNumerator false S form = 0) (k : ℂ) (v : Fibre) :
    gluedHomogeneousNumerator true S form (k, v) = 0 := by
  by_cases hv : v = 0
  · simp [hv, gluedHomogeneousNumerator]
  have hC : Continuous (fun t : ℂ => gluedHomogeneousNumerator true S form (t, v)) := by
    apply Differentiable.continuous (𝕜 := ℂ)
    apply differentiableOn_univ.mp
    apply (gluedHomogeneousNumerator_differentiableOn true S form).comp
    · exact (differentiable_id.prodMk (differentiable_const v)).differentiableOn
    · exact fun _ _ => hv
  have hD : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  have hs : ({0}ᶜ : Set ℂ) ⊆ {t | gluedHomogeneousNumerator true S form (t, v) = 0} := by
    intro t ht
    change gluedHomogeneousNumerator true S form (t, v) = 0
    rw [gluedHomogeneousNumerator_baseTransition S form t ht v, h]
    simp
  exact (closure_minimal hs (isClosed_eq hC continuous_const)) (hD k)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- The pair of analytic point-jet conditions detects the actual odd
global section of the double-pole term. -/
theorem actualOddPoleForm_eq_zero_of_point_jets (S : Set CompactAmbient)
    (hS : ∀ x ∈ S, ambientSignHomeomorphism x ∈ S) (form : GloballyRepresentedPoleForms 5 2 S)
    (hOdd : globalPoleSign 5 2 S hS form = -form)
    (h₀ : actualPoleNumeratorGerm S form witnessPoint0Coordinates ∈
      (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2))
    (h₁ : actualPoleNumeratorGerm S form witnessPoint1Coordinates ∈
      (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2)) : form = 0 := by
  obtain ⟨N, hN⟩ := actualOddDoublePoleNumerator_exists S hS form hOdd
  rw [actualPoleNumeratorGerm_eq S form N hN] at h₀ h₁
  have j₀ : N.firstJet 0 0 0 0 = 0 := by
    simpa [witnessPoint0Coordinates] using (analyticNumerator_mem_pointIdeal_iff N _ _ _ _).mp h₀
  have j₁ : N.firstJet (-5) 1 0 (-1) = 0 := by
    simpa [witnessPoint1Coordinates] using (analyticNumerator_mem_pointIdeal_iff N _ _ _ _).mp h₁
  obtain ⟨ha₀, ha₁, ha₂, hb₀, hb₁, hb₂, hc₀, hc₁, hd₀, hd₁⟩ :=
    N.coefficients_eq_zero_of_jets (show (-5 : ℂ) ≠ 0 by norm_num) j₀ j₁
  have hf : gluedHomogeneousNumerator false S form = 0 := by
    funext x
    change (actualDoublePoleNumeratorCharts S form).finite (x.1, x.2) = 0
    rw [hN]
    simp [OddNumerator.A, OddNumerator.B, OddNumerator.C, OddNumerator.D,
      ha₀, ha₁, ha₂, hb₀, hb₁, hb₂, hc₀, hc₁, hd₀, hd₁]
  apply globalPoleForm_eq_zero_of_coefficients 2 S form (fun a => normalizedPatchFrame a.2)
  rintro ⟨b, p⟩ y
  obtain ⟨x, hp, hx⟩ := homogeneousChartLift_exists p y
  have h := gluedHomogeneousNumerator_eq_chart b S form x p (hp.symm ▸ one_ne_zero)
  have hz : gluedHomogeneousNumerator b S form x = 0 := by
    cases b
    · rw [hf]; rfl
    · exact gluedHomogeneousNumerator_infinity_eq_zero S form hf x.1 x.2
  rw [hz, numeratorOnHomogeneousChart, hp, mul_one, hx] at h
  exact ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

#print axioms actualPoleNumeratorGerm_eq
#print axioms actualOddPoleForm_eq_zero_of_point_jets

end

end MumfordUpstream.CubicAmbientTopology
