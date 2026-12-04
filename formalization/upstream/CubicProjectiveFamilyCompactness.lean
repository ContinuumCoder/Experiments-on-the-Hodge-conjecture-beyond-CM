import MumfordUpstream.CubicAmbientAnalyticAtlas
import Mathlib.Topology.Maps.Proper.Basic

/-! Compactness for the projective Jacobian equations with polynomial
coefficient parameters in the actual compact analytic ambient space. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Topology Set MvPolynomial
open Mumford.Cubic
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u
variable {ι : Type u}

def evaluateFamilyChart (P : MvPolynomial (Fin 6) (MvPolynomial ι ℂ))
    (a : AmbientChartIndex) (t : (ι → ℂ) × AmbientModel) : ℂ :=
  eval (dehomogenizedLift a.2 (modelToPatch a.2 t.2)) (MvPolynomial.map (eval t.1) P)

private theorem continuous_parameter_eval (p : MvPolynomial ι ℂ) :
    Continuous (fun t : ι → ℂ => eval t p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (continuous_const : Continuous (fun _ : ι → ℂ => c))
  | add p q hp hq => exact (hp.add hq).congr (fun _ => by simp)
  | mul_X p i hp => exact (hp.mul (continuous_apply i)).congr (fun _ => by simp)

private theorem continuous_evaluateFamilyChart (P : MvPolynomial (Fin 6) (MvPolynomial ι ℂ))
    (a : AmbientChartIndex) : Continuous (evaluateFamilyChart P a) := by
  unfold evaluateFamilyChart
  induction P using MvPolynomial.induction_on with
  | C c => exact ((continuous_parameter_eval c).comp continuous_fst).congr (fun _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (fun _ => by simp)
  | mul_X p i hp =>
      have hx : Continuous (fun x : AmbientModel => dehomogenizedLift a.2 (modelToPatch a.2 x) i) := by
        simpa only [eval_X] using (ambientPolynomial_contDiff a 0 (X i)).continuous
      exact (hp.mul (hx.comp continuous_snd)).congr (fun _ => by simp)

/-- The homogeneous Jacobian equations on each projective chart, after
specializing the coefficient parameters. -/
def projectiveFamilyJacobianLocus
    (P : Bool → MvPolynomial (Fin 6) (MvPolynomial ι ℂ)) (t : ι → ℂ) : Set CompactAmbient :=
  {z | ∀ a, z ∈ (ambientAnalyticChart a).source →
    evaluateFamilyChart (P a.1) a (t, ambientAnalyticChart a z) = 0 ∧
    ∀ i, evaluateFamilyChart (pderiv i (P a.1)) a (t, ambientAnalyticChart a z) = 0}

private def badFamilyChart
    (P : Bool → MvPolynomial (Fin 6) (MvPolynomial ι ℂ)) (a : AmbientChartIndex) :
    Set ((ι → ℂ) × AmbientModel) :=
  {t | evaluateFamilyChart (P a.1) a t = 0 ∧ ∀ i, evaluateFamilyChart (pderiv i (P a.1)) a t = 0}ᶜ

private theorem isOpen_badFamilyChart (P : Bool → MvPolynomial (Fin 6) (MvPolynomial ι ℂ))
    (a : AmbientChartIndex) : IsOpen (badFamilyChart P a) := by
  rw [badFamilyChart, isOpen_compl_iff]
  have he : {t : (ι → ℂ) × AmbientModel | evaluateFamilyChart (P a.1) a t = 0 ∧
      ∀ i, evaluateFamilyChart (pderiv i (P a.1)) a t = 0} =
      {t | evaluateFamilyChart (P a.1) a t = 0} ∩
        ⋂ i, {t | evaluateFamilyChart (pderiv i (P a.1)) a t = 0} := by
    ext t; simp
  rw [he]
  exact (isClosed_eq (continuous_evaluateFamilyChart (P a.1) a) continuous_const).inter
    (isClosed_iInter fun i => isClosed_eq (continuous_evaluateFamilyChart (pderiv i (P a.1)) a) continuous_const)

theorem isClosed_projectiveFamilyJacobianLocus
    (P : Bool → MvPolynomial (Fin 6) (MvPolynomial ι ℂ)) :
    IsClosed {pair : (ι → ℂ) × CompactAmbient | pair.2 ∈ projectiveFamilyJacobianLocus P pair.1} := by
  classical
  rw [← isOpen_compl_iff]
  let Ψ (a : AmbientChartIndex) : ((ι → ℂ) × AmbientModel) → (ι → ℂ) × CompactAmbient :=
    Prod.map id (ambientChartParametrization a)
  have ha (a : AmbientChartIndex) (x : AmbientModel) :
      ambientAnalyticChart a (ambientChartParametrization a x) = x := by
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).right_inv (by rw [ambientAnalyticChart_target]; trivial)
  have he : ({pair : (ι → ℂ) × CompactAmbient | pair.2 ∈ projectiveFamilyJacobianLocus P pair.1} :
      Set ((ι → ℂ) × CompactAmbient))ᶜ = ⋃ a, Ψ a '' badFamilyChart P a := by
    ext ⟨u,z⟩
    constructor
    · intro h
      have hb : ∃ a, z ∈ (ambientAnalyticChart a).source ∧
          ¬ (evaluateFamilyChart (P a.1) a (u, ambientAnalyticChart a z) = 0 ∧
          ∀ i, evaluateFamilyChart (pderiv i (P a.1)) a (u, ambientAnalyticChart a z) = 0) := by
        by_contra hn
        apply h
        intro a hz
        by_contra hw
        exact hn ⟨a,hz,hw⟩
      obtain ⟨a, hz, hb⟩ := hb
      rw [ambientAnalyticChart_source] at hz
      obtain ⟨x, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨a, (u,x), by simpa only [badFamilyChart, mem_compl_iff, mem_ofPred_eq, ha] using hb, rfl⟩
    · intro h hz
      obtain ⟨a, ⟨t,x⟩, hx, heq⟩ := mem_iUnion.mp h
      have ht : t = u := congrArg Prod.fst heq
      have hz' : ambientChartParametrization a x = z := congrArg Prod.snd heq
      subst u z
      have hm : ambientChartParametrization a x ∈ (ambientAnalyticChart a).source := by
        rw [ambientAnalyticChart_source]
        exact mem_range_self x
      have hGood := hz a hm
      simp only [ha] at hGood
      exact hx hGood
  rw [he]
  apply isOpen_iUnion
  intro a
  have hid : IsOpenMap (id : (ι → ℂ) → (ι → ℂ)) := fun U hU => by simpa using hU
  exact (hid.prodMap (ambientChartParametrization_isOpenEmbedding a).isOpenMap) _ (isOpen_badFamilyChart P a)

/-- No projective critical point can leave a chosen neighborhood of the
reference singular locus on sufficiently close coefficient fibres. -/
theorem eventually_projectiveFamilyJacobianLocus_subset
    (P : Bool → MvPolynomial (Fin 6) (MvPolynomial ι ℂ)) {t₀ : ι → ℂ}
    {U : Set CompactAmbient} (hU : IsOpen U) (h₀ : projectiveFamilyJacobianLocus P t₀ ⊆ U) :
    ∀ᶠ t in 𝓝 t₀, projectiveFamilyJacobianLocus P t ⊆ U := by
  haveI : CompactSpace CompactAmbient := compactAmbient_compactSpace
  let Z : Set ((ι → ℂ) × CompactAmbient) :=
    {pair | pair.2 ∈ projectiveFamilyJacobianLocus P pair.1} ∩ Prod.snd ⁻¹' Uᶜ
  have hZ : IsClosed Z := (isClosed_projectiveFamilyJacobianLocus P).inter (hU.isClosed_compl.preimage continuous_snd)
  have hclosed : IsClosed (Prod.fst '' Z) := isClosedMap_fst_of_compactSpace _ hZ
  have ht : t₀ ∈ (Prod.fst '' Z)ᶜ := by
    rintro ⟨⟨t,z⟩, ⟨hz, hzn⟩, rfl⟩
    exact hzn (h₀ hz)
  filter_upwards [hclosed.isOpen_compl.mem_nhds ht] with t ht
  intro z hz
  by_contra hn
  exact ht ⟨(t,z), ⟨hz, hn⟩, rfl⟩

#print axioms isClosed_projectiveFamilyJacobianLocus
#print axioms eventually_projectiveFamilyJacobianLocus_subset

end

end MumfordUpstream.CubicAmbientTopology
