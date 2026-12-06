import MumfordUpstream.CubicFamilyPointKernel
import MumfordUpstream.CubicAmbientPolePullback

/-! Pole forms on the actual affine charts of all moving cubic
complements, using their own normalized defining equations. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev F (q : CubicPlaneParameter) (a : AmbientChartIndex) := cubicAnalyticEquation (coefficients q.rows q.2) a

def cubicFamilyAffineComplement (q : CubicPlaneParameter) (a : AmbientChartIndex) : Opens AmbientModel :=
  ⟨{x | F q a x ≠ 0}, isOpen_ne_fun (cubicAnalyticEquation_contDiff _ a ∞).continuous continuous_const⟩

theorem cubicFamilyAffineComplement_preimage (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    (cubicFamilyAffineComplement q a : Set AmbientModel) =
      ambientChartParametrization a ⁻¹' (cubicFamilyComplement q : Set ambientTop) := by
  ext x
  change F q a x ≠ 0 ↔ ambientChartParametrization a x ∉ range (cubicFamilyClosedInclusion q)
  rw [cubicFamilyClosedInclusion_range]
  exact (not_congr (cubicAnalyticLocus_chart _ a x)).symm

def cubicFamilyComplementChart (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    cubicFamilyAffineComplement q a → cubicFamilyComplement q :=
  fun x => ⟨ambientChartParametrization a x.val, by
    change x.val ∈ ambientChartParametrization a ⁻¹' (cubicFamilyComplement q : Set ambientTop)
    rw [← cubicFamilyAffineComplement_preimage q a]
    exact x.property⟩

theorem cubicFamilyComplementChart_holomorphic (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (cubicFamilyComplementChart q a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ambientChartParametrization_contMDiff a).comp contMDiff_subtype_val

def cubicFamilyAffineEquation (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    C^∞⟮𝓘(ℂ, AmbientModel), ↥(cubicFamilyAffineComplement q a); 𝓘(ℂ), ℂ⟯ :=
  ⟨fun x => F q a x.val, (cubicAnalyticEquation_contDiff _ a ∞).contMDiff.comp contMDiff_subtype_val⟩

def cubicFamilyAffineReciprocal (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    C^∞⟮𝓘(ℂ, AmbientModel), ↥(cubicFamilyAffineComplement q a); 𝓘(ℂ), ℂ⟯ := by
  refine ⟨fun x => (F q a x.val)⁻¹, ?_⟩
  let U := cubicFamilyAffineComplement q a
  have h : ContDiffOn ℂ ∞ (fun x => (F q a x)⁻¹) (U : Set AmbientModel) :=
    (cubicAnalyticEquation_contDiff _ a ∞).contDiffOn.inv (fun _ hx => hx)
  intro x
  have hc := ((h x.val x.property).contDiffAt (U.isOpen.mem_nhds x.property)).contMDiffAt
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℂ, AmbientModel)) (I' := 𝓘(ℂ)) (U := U)
    (f := fun y : AmbientModel => (F q a y)⁻¹) (x := x)).mpr hc

theorem cubicFamilyAffineEquation_mul_reciprocal (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    cubicFamilyAffineEquation q a * cubicFamilyAffineReciprocal q a = 1 := by
  ext x
  change F q a x.val * (F q a x.val)⁻¹ = 1
  exact mul_inv_cancel₀ x.property

abbrev CubicFamilyAffineForms (q : CubicPlaneParameter) (a : AmbientChartIndex) (n : ℕ) :=
  Holomorphic.DeRhamComplex.forms AmbientModel (↥(cubicFamilyAffineComplement q a)) n

/-- A numerator on the actual moving chart gives a form of the specified
order on its true complement. -/
def cubicFamilyAffinePoleForm (q : CubicPlaneParameter) (a : AmbientChartIndex) (j k : ℕ) :
    HolomorphicFormsOnModel j →ₗ[ℂ] CubicFamilyAffineForms q a j :=
  (Holomorphic.FunctionMultiplication.multiplyByHolomorphicFunction (cubicFamilyAffineReciprocal q a ^ k) j).comp
    (Holomorphic.HolomorphicPullback.pullback (Subtype.val : cubicFamilyAffineComplement q a → AmbientModel) contMDiff_subtype_val j)

theorem cubicFamilyAffinePoleForm_clear_denominator (q : CubicPlaneParameter) (a : AmbientChartIndex)
    (j k : ℕ) (form : HolomorphicFormsOnModel j) :
    cubicFamilyAffineEquation q a ^ k • (cubicFamilyAffinePoleForm q a j k form) =
      Holomorphic.HolomorphicPullback.pullback
        (Subtype.val : cubicFamilyAffineComplement q a → AmbientModel) contMDiff_subtype_val j form := by
  let r : CubicFamilyAffineForms q a j := Holomorphic.HolomorphicPullback.pullback
    (Subtype.val : cubicFamilyAffineComplement q a → AmbientModel) contMDiff_subtype_val j form
  change cubicFamilyAffineEquation q a ^ k • (cubicFamilyAffineReciprocal q a ^ k • r) = r
  rw [← mul_smul,← mul_pow,cubicFamilyAffineEquation_mul_reciprocal,one_pow,one_smul]

#print axioms cubicFamilyComplementChart_holomorphic
#print axioms cubicFamilyAffinePoleForm_clear_denominator

end

end MumfordUpstream.CubicAmbientTopology
