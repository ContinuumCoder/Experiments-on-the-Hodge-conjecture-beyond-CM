import MumfordUpstream.CubicHolomorphicPoles
import MumfordUpstream.CubicAmbientSingularCoordinates
import Mumford.ExteriorPoleDerivative
import OAI.Analysis.DifferentialForms.Manifold.NormedSpace
import OAI.Analysis.DifferentialForms.Manifold.OpenEquivalence

/-! # The holomorphic differential between the two local pole terms -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] OAI.Analysis.DifferentialForms.Manifold.ComplexCharts.complexManifold_isRealSmooth

private def modelCoefficients {p : ℕ} : HolomorphicFormsOnModel p →ₗ[ℂ] Basic.SmoothForm AmbientModel p :=
  NormedSpace.smoothFormManifoldEquiv.symm.toLinearMap.comp
    (Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel p)

private def openCoefficients {a : AmbientChartIndex} {p : ℕ} (η : HolomorphicFormsOnAffineComplement a p) :
    OpenD.SmoothOpenForm (affineComplement a) p :=
  (OpenEquivalence.smoothOpenManifoldEquiv (affineComplement a) p).symm
    (Holomorphic.DeRhamComplex.inclusion AmbientModel (↥(affineComplement a)) p η)

private theorem openCoefficients_injective {a : AmbientChartIndex} {p : ℕ} :
    Function.Injective (openCoefficients (a := a) (p := p)) :=
  (OpenEquivalence.smoothOpenManifoldEquiv (affineComplement a) p).symm.injective.comp
    (Holomorphic.HolomorphicPullback.inclusion_injective p)

private theorem modelCoefficients_d {p : ℕ} (η : HolomorphicFormsOnModel p) :
    modelCoefficients (Holomorphic.DeRhamComplex.differential AmbientModel AmbientModel p η) =
      Basic.SmoothForm.d (modelCoefficients η) := by
  change (Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel (p + 1)
    (Holomorphic.DeRhamComplex.differential AmbientModel AmbientModel p η)).toNormedSpace = _
  rw [Holomorphic.DeRhamComplex.inclusion_differential, Algebra.SmoothManifoldForm.toNormedSpace_d]
  rfl

private theorem openCoefficients_d {a : AmbientChartIndex} {p : ℕ} (η : HolomorphicFormsOnAffineComplement a p) :
    openCoefficients (Holomorphic.DeRhamComplex.differential AmbientModel (↥(affineComplement a)) p η) =
      OpenD.SmoothOpenForm.d (openCoefficients η) := by
  unfold openCoefficients
  rw [Holomorphic.DeRhamComplex.inclusion_differential, OpenEquivalence.smoothOpenManifoldEquiv_symm_d]

private theorem modelCoefficients_smul {p : ℕ}
    (f : C^∞⟮𝓘(ℂ, AmbientModel), AmbientModel; 𝓘(ℂ), ℂ⟯) (η : HolomorphicFormsOnModel p) (x : AmbientModel) :
    modelCoefficients (f • η) x = f x • modelCoefficients η x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem openCoefficients_smul {a : AmbientChartIndex} {p : ℕ}
    (f : C^∞⟮𝓘(ℂ, AmbientModel), ↥(affineComplement a); 𝓘(ℂ), ℂ⟯)
    (η : HolomorphicFormsOnAffineComplement a p) (x : affineComplement a) :
    openCoefficients (f • η) x = f x • openCoefficients η x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem openCoefficients_pullback {a : AmbientChartIndex} {p : ℕ} (η : HolomorphicFormsOnModel p)
    (x : affineComplement a) :
    openCoefficients (Holomorphic.HolomorphicPullback.pullback (Subtype.val : affineComplement a → AmbientModel)
      contMDiff_subtype_val p η) x = modelCoefficients η x.val := by
  unfold openCoefficients
  rw [Holomorphic.HolomorphicPullback.pullback_inclusion, OpenEquivalence.smoothOpenManifoldEquiv_symm_apply,
    Algebra.SmoothManifoldForm.pullback_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  let e := _root_.NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val
  let o := OpenEquivalence.openTangentEquiv x
  let ηx := (Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel p η) x.val
  let T := mfderiv 𝓘(ℝ, AmbientModel) 𝓘(ℝ, AmbientModel) (Subtype.val : affineComplement a → AmbientModel) x
  change ηx (fun i => T (o.symm (v i))) = ηx (fun i => e.symm (v i))
  apply congrArg ηx
  funext i
  apply e.injective
  change o (o.symm (v i)) = e (e.symm (v i))
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

private theorem openCoefficients_pole {a : AmbientChartIndex} {p : ℕ}
    (k : ℕ) (η : HolomorphicFormsOnModel p) (x : affineComplement a) :
    openCoefficients (affinePoleForm a p k η) x =
      (ambientDefiningFunction a x.val)⁻¹ ^ k • modelCoefficients η x.val := by
  let g := affineEquationReciprocal a ^ k
  let ρ := Holomorphic.HolomorphicPullback.pullback (Subtype.val : affineComplement a → AmbientModel)
    contMDiff_subtype_val p η
  change openCoefficients (g • ρ) x = _
  rw [openCoefficients_smul, openCoefficients_pullback]
  rfl

private def affineEquationModel (a : AmbientChartIndex) : C^∞⟮𝓘(ℂ, AmbientModel), AmbientModel; 𝓘(ℂ), ℂ⟯ :=
  ⟨ambientDefiningFunction a, (ambientDefiningFunction_contDiff a ∞).contMDiff⟩

/-- The numerator of the exterior derivative after clearing the squared local equation. -/
def affinePoleDifferentialNumerator (a : AmbientChartIndex) (p : ℕ) (η : HolomorphicFormsOnModel p) :
    HolomorphicFormsOnModel (p + 1) :=
  (2 : ℂ) • (affineEquationModel a • Holomorphic.DeRhamComplex.differential AmbientModel AmbientModel p η) -
    Holomorphic.DeRhamComplex.differential AmbientModel AmbientModel p (affineEquationModel a • η)

private theorem affinePoleDifferentialNumerator_coefficients (a : AmbientChartIndex) (p : ℕ)
    (η : HolomorphicFormsOnModel p) (x : AmbientModel) :
    modelCoefficients (affinePoleDifferentialNumerator a p η) x =
      (2 * ambientDefiningFunction a x) • extDeriv (fun y => modelCoefficients η y) x -
        extDeriv (fun y => ambientDefiningFunction a y • modelCoefficients η y) x := by
  rw [affinePoleDifferentialNumerator, map_sub, map_smul]
  change (2 : ℂ) • modelCoefficients
      (affineEquationModel a • Holomorphic.DeRhamComplex.differential AmbientModel AmbientModel p η) x -
    modelCoefficients (Holomorphic.DeRhamComplex.differential AmbientModel AmbientModel p
      (affineEquationModel a • η)) x = _
  rw [modelCoefficients_smul, modelCoefficients_d, modelCoefficients_d, smul_smul]
  change (2 * ambientDefiningFunction a x) • extDeriv (fun y => modelCoefficients η y) x -
    extDeriv (fun y => modelCoefficients (affineEquationModel a • η) y) x = _
  have h : (fun y => modelCoefficients (affineEquationModel a • η) y) =
      (fun y => ambientDefiningFunction a y • modelCoefficients η y) :=
    funext fun y => modelCoefficients_smul (affineEquationModel a) η y
  rw [h]

private theorem equation_real_differentiableAt (a : AmbientChartIndex) (x : AmbientModel) :
    DifferentiableAt ℝ (ambientDefiningFunction a) x :=
  ((ambientDefiningFunction_contDiff a ∞).differentiable (by simp) x).restrictScalars ℝ

/-- The cleared numerator of the actual differential vanishes at any singular
point of the defining function in the chart. -/
theorem affinePoleDifferentialNumerator_at_singular (a : AmbientChartIndex) (p : ℕ)
    (η : HolomorphicFormsOnModel p) (x : AmbientModel)
    (h₀ : ambientDefiningFunction a x = 0) (h₁ : fderiv ℝ (ambientDefiningFunction a) x = 0) :
    Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel (p + 1)
      (affinePoleDifferentialNumerator a p η) x = 0 := by
  let ν := affinePoleDifferentialNumerator a p η
  have hw : DifferentiableAt ℝ (fun y => modelCoefficients η y) x :=
    (modelCoefficients η).smooth.differentiable (by simp) x
  have hz : modelCoefficients ν x = 0 := by
    rw [show ν = affinePoleDifferentialNumerator a p η from rfl, affinePoleDifferentialNumerator_coefficients]
    exact Mumford.extDeriv_simplePoleNumerator_singular (equation_real_differentiableAt a x) hw h₀ h₁
  apply ContinuousAlternatingMap.ext
  intro v
  let e := _root_.NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have h := congrArg (fun w : Basic.FormValue AmbientModel (p + 1) => w (fun i => e (v i))) hz
  have hv : (fun i => e.symm (e (v i))) = v := funext fun i => e.symm_apply_apply (v i)
  change (Holomorphic.DeRhamComplex.inclusion AmbientModel AmbientModel (p + 1) ν x)
    (fun i => e.symm (e (v i))) = 0 at h
  rw [hv] at h
  exact h

/-- The differential of the native holomorphic simple-pole form is the
double-pole form with its cleared numerator. -/
theorem differential_affineSimplePole (a : AmbientChartIndex) (p : ℕ) (η : HolomorphicFormsOnModel p) :
    Holomorphic.DeRhamComplex.differential AmbientModel (↥(affineComplement a)) p (affinePoleForm a p 1 η) =
      affinePoleForm a (p + 1) 2 (affinePoleDifferentialNumerator a p η) := by
  apply openCoefficients_injective (a := a)
  apply OpenD.SmoothOpenForm.ext
  intro x
  rw [openCoefficients_d, OpenD.SmoothOpenForm.d_apply, openCoefficients_pole,
    affinePoleDifferentialNumerator_coefficients]
  have hEq : (openCoefficients (affinePoleForm a p 1 η)).extension =ᶠ[𝓝 (x.val)]
      (fun y => (ambientDefiningFunction a y)⁻¹ • modelCoefficients η y) := by
    filter_upwards [(affineComplement a).isOpen.mem_nhds x.property] with y hy
    rw [show (openCoefficients (affinePoleForm a p 1 η)).extension y =
       openCoefficients (affinePoleForm a p 1 η) ⟨y, hy⟩ from OpenD.SmoothOpenForm.extension_apply _ ⟨y, hy⟩,
       openCoefficients_pole, pow_one]
  rw [hEq.extDeriv_eq]
  have hw : DifferentiableAt ℝ (fun y => modelCoefficients η y) x.val :=
    (modelCoefficients η).smooth.differentiable (by simp) x.val
  have hf : ambientDefiningFunction a x.val ≠ 0 := x.property
  have h := Mumford.extDeriv_simplePoleCleared (equation_real_differentiableAt a x.val) hw hf
  rw [← h, smul_smul, ← mul_pow, inv_mul_cancel₀ hf, one_pow, one_smul]

/-- The two witness points in the local model of the finite chart with `e=1`. -/
def finiteESingularSet : Set AmbientModel :=
  (fun a : Mumford.Cubic.WitnessAffine => witnessAffineToAmbientModel a.val) ''
    Mumford.Cubic.witnessAffineSingularPoints

/-- On the actual finite chart containing the two singular points, the differential
sends simple poles of degree four to double poles with the two numerator vanishings. -/
theorem differential_finiteEChartSimplePole_mem (η : HolomorphicFormsOnModel 4) :
    Holomorphic.DeRhamComplex.differential AmbientModel (↥(affineComplement finiteEChart)) 4
      (affinePoleForm finiteEChart 4 1 η) ∈ affineDoublePoleForms finiteEChart finiteESingularSet := by
  rw [differential_affineSimplePole]
  apply Submodule.mem_map_of_mem
  rintro x ⟨a, ha, rfl⟩
  obtain ⟨h₀, h₁⟩ := ambientDefiningFunction_at_singular_witness a ha
  exact affinePoleDifferentialNumerator_at_singular finiteEChart 4 η _ h₀ h₁

#print axioms differential_affineSimplePole
#print axioms differential_finiteEChartSimplePole_mem

end

end MumfordUpstream.CubicAmbientTopology
