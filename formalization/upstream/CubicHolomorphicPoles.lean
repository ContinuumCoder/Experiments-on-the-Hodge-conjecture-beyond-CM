import MumfordUpstream.CubicAmbientHolomorphicForms
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Bounded poles on the affine charts of the cubic complement -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

def affineComplement (a : AmbientChartIndex) : Opens AmbientModel :=
  ⟨{x | ambientDefiningFunction a x ≠ 0},
    (isClosed_eq (ambientDefiningFunction_contDiff a ∞).continuous continuous_const).isOpen_compl⟩

theorem affineComplement_preimage (a : AmbientChartIndex) :
    (affineComplement a : Set AmbientModel) = ambientChartParametrization a ⁻¹' (ambientComplement : Set ambientTop) := by
  ext x
  exact not_congr (ambientDefiningFunction_zero_iff a x)

def affineEquationOnComplement (a : AmbientChartIndex) : C^∞⟮𝓘(ℂ, AmbientModel), ↥(affineComplement a); 𝓘(ℂ), ℂ⟯ :=
  ⟨fun x => ambientDefiningFunction a x.val, (ambientDefiningFunction_contDiff a ∞).contMDiff.comp
    contMDiff_subtype_val⟩

def affineEquationReciprocal (a : AmbientChartIndex) :
    C^∞⟮𝓘(ℂ, AmbientModel), ↥(affineComplement a); 𝓘(ℂ), ℂ⟯ := by
  refine ⟨fun x => (ambientDefiningFunction a x.val)⁻¹, ?_⟩
  have h : ContDiffOn ℂ ∞ (fun x => (ambientDefiningFunction a x)⁻¹) (affineComplement a : Set AmbientModel) :=
    (ambientDefiningFunction_contDiff a ∞).contDiffOn.inv (fun _ hx => hx)
  intro x
  have hc := ((h x.val x.property).contDiffAt ((affineComplement a).isOpen.mem_nhds x.property)).contMDiffAt
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℂ, AmbientModel)) (I' := 𝓘(ℂ)) (U := affineComplement a)
    (f := fun y : AmbientModel => (ambientDefiningFunction a y)⁻¹) (x := x)).mpr hc

theorem affineEquation_mul_reciprocal (a : AmbientChartIndex) :
    affineEquationOnComplement a * affineEquationReciprocal a = 1 := by
  ext x
  change ambientDefiningFunction a x.val * (ambientDefiningFunction a x.val)⁻¹ = 1
  exact mul_inv_cancel₀ x.property

abbrev HolomorphicFormsOnModel (n : ℕ) := Holomorphic.DeRhamComplex.forms AmbientModel AmbientModel n

abbrev HolomorphicFormsOnAffineComplement (a : AmbientChartIndex) (n : ℕ) :=
  Holomorphic.DeRhamComplex.forms AmbientModel (↥(affineComplement a)) n

/-- A local holomorphic numerator defines a form of the indicated pole order
on the genuine open complement. -/
def affinePoleForm (a : AmbientChartIndex) (p k : ℕ) :
    HolomorphicFormsOnModel p →ₗ[ℂ] HolomorphicFormsOnAffineComplement a p :=
  (Holomorphic.FunctionMultiplication.multiplyByHolomorphicFunction (affineEquationReciprocal a ^ k) p).comp
    (Holomorphic.HolomorphicPullback.pullback (Subtype.val : affineComplement a → AmbientModel)
      contMDiff_subtype_val p)

theorem affinePoleForm_clear_denominator (a : AmbientChartIndex) (p k : ℕ) (η : HolomorphicFormsOnModel p) :
    affineEquationOnComplement a ^ k • (affinePoleForm a p k η) =
      Holomorphic.HolomorphicPullback.pullback (Subtype.val : affineComplement a → AmbientModel)
        contMDiff_subtype_val p η := by
  let r : HolomorphicFormsOnAffineComplement a p :=
    Holomorphic.HolomorphicPullback.pullback (Subtype.val : affineComplement a → AmbientModel)
      contMDiff_subtype_val p η
  change affineEquationOnComplement a ^ k • (affineEquationReciprocal a ^ k • r) = r
  rw [← mul_smul, ← mul_pow, affineEquation_mul_reciprocal, one_pow, one_smul]

/-- The local double-pole term whose cleared numerator vanishes at the points in `S`. -/
def affinePointVanishingForms (p : ℕ) (S : Set AmbientModel) : Submodule ℂ (HolomorphicFormsOnModel p) where
  carrier := {a | ∀ x ∈ S, Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel p a x = 0}
  zero_mem' x _ := by simp
  add_mem' ha hb x hx := by
    simp only [map_add]
    change Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel p _ x +
      Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel p _ x = 0
    rw [ha x hx, hb x hx, add_zero]
  smul_mem' c _ ha x hx := by
    simp only [map_smul]
    change c • Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel p _ x = 0
    rw [ha x hx]
    exact _root_.smul_zero (A := OAI.Analysis.DifferentialForms.Manifold.Basic.FormValue AmbientModel p) c

/-- Local last term of the two-term pole complex as a subspace of actual
holomorphic top forms on the affine complement. -/
def affineDoublePoleForms (a : AmbientChartIndex) (S : Set AmbientModel) :
    Submodule ℂ (HolomorphicFormsOnAffineComplement a 5) :=
  (affinePointVanishingForms 5 S).map (affinePoleForm a 5 2)

#print axioms affineComplement_preimage
#print axioms affinePoleForm_clear_denominator
#print axioms affineDoublePoleForms

end

end MumfordUpstream.CubicAmbientTopology
