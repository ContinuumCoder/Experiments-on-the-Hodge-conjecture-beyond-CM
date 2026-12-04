import MumfordUpstream.CubicAmbientSignHomotopy
import MumfordUpstream.CubicFamilyDeligne
import MumfordUpstream.CubicProjectiveRegularChart
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Scaling the homogeneous covering coordinate by a square root gives
the actual compact comparison for a fixed nonzero parameter. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicAmbientSignHomotopy
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The normalized equation may be tested on any nonzero homogeneous
representative in either base chart. -/
theorem cubicAnalyticLocus_chartInclusion_iff (A : CubicCoefficients ℂ) (b : Bool)
    (h : ℂ) (v : FibreNonzero) :
    chartInclusion b (h,Projectivization.mk' ℂ v) ∈ cubicAnalyticLocus A ↔
      cubicHomogeneousEquation A b h v.val = 0 := by
  obtain ⟨p,u,hu⟩ := projectivePatchMap_lift b (h,Projectivization.mk' ℂ v)
  rw [← hu, projectivePatchMap_mem_cubicAnalyticLocus_iff]
  have hcoord : (u (baseCoord p),Projectivization.mk' ℂ (fibreNormalized p u)) = (h,Projectivization.mk' ℂ v) :=
    (chartInclusion_isOpenEmbedding b).injective hu
  have hb : u (baseCoord p) = h := congrArg Prod.fst hcoord
  have hf := congrArg Prod.snd hcoord
  change Projectivization.mk ℂ (fibreNormalized p u).val (fibreNormalized p u).property =
    Projectivization.mk ℂ v.val v.property at hf
  obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hf
  have hr₀ : r ≠ 0 := by
    intro hn
    apply (fibreNormalized p u).property
    exact hr.symm.trans (by rw [hn,zero_smul])
  have g := cubicAnalyticEquation_eq_homogeneous A b p ((modelToPatch p).symm u)
  simp only [cubicAnalyticEquation, ContinuousLinearEquiv.apply_symm_apply] at g
  change MvPolynomial.eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) =
    cubicHomogeneousEquation A b (u (baseCoord p)) (fibreNormalized p u).val at g
  rw [g,hb,← hr,cubicHomogeneousEquation_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ hr₀)]

/-- The compact equation before division by the square root of the fixed
parameter. The branch term is multiplied by the scalar in both charts. -/
def twistedCubicHomogeneousEquation (A : CubicCoefficients ℂ) (c : ℂ) (b : Bool) (h : ℂ) (v : Fibre) : ℂ :=
  v 0 * (v 4)^2 + c * (cubicHomogeneousEquation A b h v - v 0 * (v 4)^2)

theorem twistedCubicHomogeneousEquation_scale (A : CubicCoefficients ℂ) (s : ℂˣ) (b : Bool)
    (h : ℂ) (v : FibreNonzero) :
    twistedCubicHomogeneousEquation A ((s : ℂ)^2) b h (coveringScaledFibre s v).val =
      (s : ℂ)^2 * cubicHomogeneousEquation A b h v.val := by
  rw [twistedCubicHomogeneousEquation, coveringScaledFibre_val]
  cases b <;> simp [cubicHomogeneousEquation, Mumford.CubicDivisorTransition.finiteEquation,
    Mumford.CubicDivisorTransition.infinityEquation] <;> ring

/-- The unnormalized compact hypersurface, tested on the homogeneous
representatives of its actual projective points. -/
def twistedCubicAnalyticLocus (A : CubicCoefficients ℂ) (c : ℂ) : Set CompactAmbient :=
  {x | ∀ (b : Bool) (h : ℂ) (v : FibreNonzero), chartInclusion b (h,Projectivization.mk' ℂ v) = x →
    twistedCubicHomogeneousEquation A c b h v.val = 0}

private theorem coveringScaledFibre_inv (s : ℂˣ) (v : FibreNonzero) :
    coveringScaledFibre s (coveringScaledFibre s⁻¹ v) = v := by
  apply Subtype.ext
  simp only [coveringScaledFibre_val]
  funext i
  fin_cases i <;> simp

private theorem ambientCoveringScale_inv_apply (s : ℂˣ) (x : CompactAmbient) :
    ambientCoveringScale s⁻¹ (ambientCoveringScale s x) = x := by
  exact (ambientCoveringScale s).left_inv x

/-- The two actual compact models have the same fibres after the
covering-coordinate scaling. -/
theorem ambientCoveringScale_mem_twisted_iff (A : CubicCoefficients ℂ) (s : ℂˣ) (x : CompactAmbient) :
    ambientCoveringScale s x ∈ twistedCubicAnalyticLocus A ((s : ℂ)^2) ↔ x ∈ cubicAnalyticLocus A := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := ambientAnalyticCharts_cover x
    rw [ambientAnalyticChart_source] at ha
    obtain ⟨u,rfl⟩ := ha
    rcases a with ⟨b,p⟩
    let v := modelToPatch p u
    let w := fibreNormalized p v
    let h₀ := v (baseCoord p)
    change _ ∈ cubicAnalyticLocus A
    apply (cubicAnalyticLocus_chartInclusion_iff A b h₀ w).mpr
    have h₁ := h b h₀ (coveringScaledFibre s w) (ambientCoveringScale_chart s b h₀ w).symm
    rw [twistedCubicHomogeneousEquation_scale] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ s.ne_zero)
  · intro h b h₀ v hv
    have he := congrArg (ambientCoveringScale s⁻¹) hv
    rw [ambientCoveringScale_chart, ambientCoveringScale_inv_apply] at he
    have h₁ := (cubicAnalyticLocus_chartInclusion_iff A b h₀ (coveringScaledFibre s⁻¹ v)).mp (he.symm ▸ h)
    have h₂ := twistedCubicHomogeneousEquation_scale A s b h₀ (coveringScaledFibre s⁻¹ v)
    rw [coveringScaledFibre_inv, h₁, mul_zero] at h₂
    exact h₂

/-- A square root of the nonzero fixed parameter induces a global
homeomorphism of the actual compact models, across both projective charts. -/
def compactCubicCoveringNormalization (A : CubicCoefficients ℂ) (s : ℂˣ) :
    cubicAnalyticLocus A ≃ₜ twistedCubicAnalyticLocus A ((s : ℂ)^2) :=
  (ambientCoveringScale s).subtype (fun x => (ambientCoveringScale_mem_twisted_iff A s x).symm)

theorem ambientSign_mem_twisted_iff (A : CubicCoefficients ℂ) (s : ℂˣ) (x : CompactAmbient) :
    ambientSignHomeomorphism x ∈ twistedCubicAnalyticLocus A ((s : ℂ)^2) ↔
      x ∈ twistedCubicAnalyticLocus A ((s : ℂ)^2) := by
  obtain ⟨u,rfl⟩ := (ambientCoveringScale s).surjective x
  rw [← ambientCoveringScale_commutes_sign, ambientCoveringScale_mem_twisted_iff,
    ambientCoveringScale_mem_twisted_iff, ambientSign_mem_cubicAnalyticLocus_iff]

/-- Choosing the square root does not affect equivariance for the covering
involutions of the two compact hypersurfaces. -/
theorem compactCubicCoveringNormalization_equivariant (A : CubicCoefficients ℂ) (s : ℂˣ)
    (x : cubicAnalyticLocus A) :
    let sign := ambientSignHomeomorphism.subtype (fun y => (ambientSign_mem_cubicAnalyticLocus_iff A y).symm)
    let signTwisted := ambientSignHomeomorphism.subtype (fun y => (ambientSign_mem_twisted_iff A s y).symm)
    compactCubicCoveringNormalization A s (sign x) = signTwisted (compactCubicCoveringNormalization A s x) :=
  Subtype.ext (ambientCoveringScale_commutes_sign s x.val)

theorem exists_compactCubicCoveringNormalization (A : CubicCoefficients ℂ) {c : ℂ} (hc : c ≠ 0) :
    Nonempty (cubicAnalyticLocus A ≃ₜ twistedCubicAnalyticLocus A c) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by decide)
  have hr₀ : r ≠ 0 := by intro h; exact hc (hr ▸ by simp [h])
  let s := Units.mk0 r hr₀
  exact ⟨hr ▸ compactCubicCoveringNormalization A s⟩

#print axioms cubicAnalyticLocus_chartInclusion_iff
#print axioms compactCubicCoveringNormalization
#print axioms compactCubicCoveringNormalization_equivariant

end

end MumfordUpstream.CubicAmbientTopology
