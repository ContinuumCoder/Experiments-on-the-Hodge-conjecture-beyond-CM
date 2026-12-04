import MumfordUpstream.CubicChartNumerator
import MumfordUpstream.CubicAmbientPoleComplex
import MumfordUpstream.ComplexCovectorType
import Mathlib.LinearAlgebra.Determinant

/-! # Holomorphic scalar coefficients of the actual numerator forms -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

private abbrev chartDomain (a : AmbientChartIndex) : Opens AmbientModel := chartPreimageOpen a ⊤

abbrev GloballyRepresentedPoleForms (p k : ℕ) (S : Set CompactAmbient) := ambientPoleFormsOnOpen p k S ⊤

/-- Global sections of the native pole sheaf recover the complement forms
with the chartwise pole condition on the whole compact ambient space. -/
def globalPoleSectionsIso (p k : ℕ) (S : Set CompactAmbient) :
    ambientGlobalSections.obj (ambientPoleForms p k S) ≅ ModuleCat.of ℂ (GloballyRepresentedPoleForms p k S) :=
  (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)
    (show IsTerminal (⊤ : Opens CompactAmbient) from isTerminalTop)).app (ambientPoleForms p k S) ≪≫
      ((ambientPoleUnderlyingIso p k S).app (op (⊤ : Opens CompactAmbient))).symm

/-- The unique chart numerator for a form represented on the whole compact ambient space. -/
def globalChartNumerator (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms p k S) :
    vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) (chartDomain a) :=
  Classical.choose (existsUnique_ambientChartNumerator a p k S ⊤ form).exists

theorem globalChartNumerator_fraction (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms p k S) :
    ambientPoleChartPullback a p ⊤ (chartDomain a) le_rfl form.val =
      affinePoleOnOpen a p k (chartDomain a) (globalChartNumerator a p k S form).val :=
  Classical.choose_spec (existsUnique_ambientChartNumerator a p k S ⊤ form).exists

set_option maxHeartbeats 1000000 in
theorem globalChartNumerator_neg (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms p k S) :
    (globalChartNumerator a p k S (-form)).val = -(globalChartNumerator a p k S form).val := by
  apply affinePoleOnOpen_injective a p k (chartDomain a)
  rw [← globalChartNumerator_fraction a p k S (-form), map_neg, ← globalChartNumerator_fraction a p k S form]
  change ambientPoleChartPullback a p ⊤ (chartDomain a) le_rfl (-form.val) =
    -(ambientPoleChartPullback a p ⊤ (chartDomain a) le_rfl form.val)
  exact map_neg _ _

private def evalCoefficients {p : ℕ} (v : Fin p → AmbientModel) : Basic.FormValue AmbientModel p →L[ℂ] ℂ :=
  (LinearMap.mkContinuous
    { toFun := fun form : Basic.FormValue AmbientModel p => form v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖v i‖) (fun form => by
      change ‖form v‖ ≤ (∏ i, ‖v i‖) * ‖form‖
      rw [mul_comm]
      exact form.le_opNorm v))

private abbrev modelChartPoint (a : AmbientChartIndex) (x : AmbientModel) : chartDomain a := ⟨x, trivial⟩

/-- Evaluation of the actual numerator on a fixed ordered family of chart tangent vectors. -/
def globalChartNumeratorValue (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms p k S) (v : Fin p → AmbientModel) (x : AmbientModel) : ℂ :=
  (Holomorphic.CoefficientMem.formToHolomorphicCoefficients (chartDomain a) p
    (globalChartNumerator a p k S form).val).val (modelChartPoint a x) v

theorem globalChartNumeratorValue_neg (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms p k S) (v : Fin p → AmbientModel) (x : AmbientModel) :
    globalChartNumeratorValue a p k S (-form) v x = -globalChartNumeratorValue a p k S form v x := by
  unfold globalChartNumeratorValue
  rw [globalChartNumerator_neg a p k S form, map_neg]
  rfl

def coordinateBasis : Fin 5 → AmbientModel := Pi.basisFun ℂ (Fin 5)

theorem globalChartNumeratorValue_top_of_basis (a : AmbientChartIndex) (k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 k S) (e : Module.Basis (Fin 5) ℂ AmbientModel)
    (v : Fin 5 → AmbientModel) (x : AmbientModel) :
    globalChartNumeratorValue a 5 k S form v x = globalChartNumeratorValue a 5 k S form e x * e.det v := by
  let c := Holomorphic.CoefficientMem.formToHolomorphicCoefficients (chartDomain a) 5
    (globalChartNumerator a 5 k S form).val
  let y := modelChartPoint a x
  obtain ⟨b, hb⟩ := MumfordUpstream.ComplexCovectorType.exists_complexAlternating_of_pure (c.val y) (c.property.1 y)
  change c.val y v = c.val y e * e.det v
  rw [← hb v, ← hb e]
  exact congrArg (fun z : AmbientModel [⋀^Fin 5]→ₗ[ℂ] ℂ => z v) (AlternatingMap.eq_smul_basis_det e b)

/-- A degree-five numerator is determined by the scalar coefficient in the coordinate volume. -/
theorem globalChartNumeratorValue_top (a : AmbientChartIndex) (k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 k S) (v : Fin 5 → AmbientModel) (x : AmbientModel) :
    globalChartNumeratorValue a 5 k S form v x =
      globalChartNumeratorValue a 5 k S form coordinateBasis x * (Matrix.of v).det := by
  simpa only [coordinateBasis, Pi.basisFun_det_apply] using
    globalChartNumeratorValue_top_of_basis a k S form (Pi.basisFun ℂ (Fin 5)) v x

/-- The evaluated numerator is holomorphic on the entire affine coordinate space. -/
theorem globalChartNumeratorValue_contDiff (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms p k S) (v : Fin p → AmbientModel) :
    ContDiff ℂ ∞ (globalChartNumeratorValue a p k S form v) := by
  let c := Holomorphic.CoefficientMem.formToHolomorphicCoefficients (chartDomain a) p
    (globalChartNumerator a p k S form).val
  have h : Set.univ ⊆ (chartDomain a : Set AmbientModel) := fun _ _ => trivial
  have hc : ContDiff ℂ ∞ (OpenD.openFormExtension (chartDomain a) c.val) :=
    contDiffOn_univ.mp (c.property.2.mono h)
  have hfun : (evalCoefficients v) ∘ OpenD.openFormExtension (chartDomain a) c.val =
      globalChartNumeratorValue a p k S form v := by
    funext x
    change (evalCoefficients v) (OpenD.openFormExtension (chartDomain a) c.val x) = _
    rw [OpenD.openFormExtension_apply (chartDomain a) c.val (modelChartPoint a x)]
    rfl
  rw [← hfun]
  exact (evalCoefficients v).contDiff.comp hc

attribute [local instance] OAI.Analysis.DifferentialForms.Manifold.ComplexCharts.complexManifold_isRealSmooth in
theorem globalChartNumeratorValue_vanishes (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms p k S) (v : Fin p → AmbientModel) (x : AmbientModel)
    (hx : ambientChartParametrization a x ∈ S) : globalChartNumeratorValue a p k S form v x = 0 := by
  let y := modelChartPoint a x
  let η := (globalChartNumerator a p k S form).val
  have h : Holomorphic.DeRhamComplex.inclusion AmbientModel (chartDomain a) p η y = 0 :=
    (globalChartNumerator a p k S form).property y hx
  change (OpenEquivalence.smoothOpenManifoldEquiv (chartDomain a) p).symm
    (Holomorphic.DeRhamComplex.inclusion AmbientModel (chartDomain a) p η) y v = 0
  rw [OpenEquivalence.smoothOpenManifoldEquiv_symm_apply, h]
  rfl

#print axioms globalChartNumerator_fraction
#print axioms globalPoleSectionsIso
#print axioms globalChartNumeratorValue_contDiff
#print axioms globalChartNumeratorValue_vanishes
#print axioms globalChartNumeratorValue_top

end

end MumfordUpstream.CubicAmbientTopology
