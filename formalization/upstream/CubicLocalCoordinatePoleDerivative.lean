import Mumford.ExteriorPoleDerivative
import MumfordUpstream.CubicAmbientSingularCoordinates
import MumfordUpstream.CubicLocalPolePresheaf
import MumfordUpstream.CubicLocalPoleCochainGerm
import MumfordUpstream.ComplexCovectorType

/-! Differentiation of a scalar multiple of a constant contracted volume. -/

namespace MumfordUpstream.CubicAmbientTopology

open ContinuousAlternatingMap TopologicalSpace Filter
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

/-- On a fixed ordered frame, differentiating a scalar times the
contraction of constant volume in one coordinate selects that partial
derivative. -/
theorem extDeriv_smul_volumeContraction_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (vol : E [⋀^Fin (n + 1)]→L[ℝ] ℂ)
    (v : Fin (n + 1) → E) (j : Fin (n + 1)) :
    extDeriv (fun y => f y • vol.curryLeft (v j)) x v =
      fderiv ℝ f x (v j) * vol v := by
  have hdf : fderiv ℝ (fun y => f y • vol.curryLeft (v j)) x =
      (fderiv ℝ f x).smulRight (vol.curryLeft (v j)) :=
    (hf.hasFDerivAt.smul_const (vol.curryLeft (v j))).fderiv
  rw [extDeriv, alternatizeUncurryFin_apply, hdf]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply]
  rw [Finset.sum_eq_single j]
  · change (-1 : ℤ) ^ (j : ℕ) • (fderiv ℝ f x (v j) • vol (Matrix.vecCons (v j) (j.removeNth v))) =
      fderiv ℝ f x (v j) • vol v
    rw [smul_comm, ← map_insertNth, Fin.insertNth_self_removeNth]
  · intro i _ hij
    let w := i.insertNth (v j) (i.removeNth v)
    have hwi : w i = v j := Fin.insertNth_apply_same _ _ _
    have hwj : w j = v j := by
      change i.insertNth (v j) (i.removeNth v) j = v j
      rw [Fin.insertNth_removeNth, Function.update_of_ne (Ne.symm hij)]
    have hw : vol w = 0 := vol.map_eq_zero_of_eq _ (hwi.trans hwj.symm) hij
    have hz : vol (Matrix.vecCons (v j) (i.removeNth v)) = 0 := by
      rw [← neg_one_pow_smul_map_insertNth, ← show w = i.insertNth (v j) (i.removeNth v) from rfl, hw,
        smul_zero]
    change (-1 : ℤ) ^ (i : ℕ) • (fderiv ℝ f x (v i) • vol (Matrix.vecCons (v j) (i.removeNth v))) = 0
    rw [hz, smul_zero, smul_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- The last coordinate in the finite witness chart, in the analytic
ambient model. -/
def finiteWitnessCoverCoordinate (x : AmbientModel) : ℂ :=
  witnessAffineToAmbientModel.symm x (Fin.last 4)

/-- The ordered frame of the same chart. -/
def finiteWitnessFrame (i : Fin 5) : AmbientModel :=
  witnessAffineToAmbientModel (Pi.single i 1)

private theorem witness_fderiv_coverDirection (x : AmbientModel) :
    fderiv ℝ (ambientDefiningFunction finiteEChart) x (finiteWitnessFrame (Fin.last 4)) =
      300 * finiteWitnessCoverCoordinate x := by
  let f := ambientDefiningFunction finiteEChart
  let d := finiteWitnessFrame (Fin.last 4)
  let a := witnessAffineToAmbientModel.symm x
  let z := finiteWitnessCoverCoordinate x
  have hf : DifferentiableAt ℂ f x :=
    (ambientDefiningFunction_contDiff finiteEChart ∞).differentiable (by simp) x
  have hd : HasDerivAt (fun t : ℂ => x + t • d) d 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt (fun t : ℂ => x i + t * d i) (d i) 0
    have hh := (hasDerivAt_const (0 : ℂ) (x i)).add ((hasDerivAt_id (0 : ℂ)).mul_const (d i))
    change HasDerivAt (fun t : ℂ => x i + t * d i) (0 + 1 * d i) 0 at hh
    simpa only [zero_add, one_mul] using hh
  have hdx : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • d) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hcomp := hdx.comp_hasDerivAt 0 hd
  simp only [Function.comp_def] at hcomp
  have hline : (fun t : ℂ => f (x + t • d)) =
      fun t => f x - 150 * z ^ 2 + 150 * (z + t) ^ 2 := by
    funext t
    have ha : x + t • d = witnessAffineToAmbientModel (a + t • Pi.single (Fin.last 4) 1) := by
      simp [a, d, finiteWitnessFrame]
    have hx : x = witnessAffineToAmbientModel a := (witnessAffineToAmbientModel.apply_symm_apply x).symm
    rw [ha, show f (witnessAffineToAmbientModel (a + t • Pi.single (Fin.last 4) 1)) =
      witnessAffineEquation (a + t • Pi.single (Fin.last 4) 1) from ambientDefiningFunction_on_witnessAffine _]
    have hfx : f x = witnessAffineEquation a :=
      (congrArg f hx).trans (ambientDefiningFunction_on_witnessAffine a)
    rw [hfx]
    simp [witnessAffineEquation, scaledCubicEquation, z, a, finiteWitnessCoverCoordinate, Fin.last]
    ring
  rw [hline] at hcomp
  have hpoly : HasDerivAt (fun t : ℂ => f x - 150 * z ^ 2 + 150 * (z + t) ^ 2) (300 * z) 0 := by
    have hquad := ((hasDerivAt_const (0 : ℂ) z).add (hasDerivAt_id 0)).pow 2
    have h := (hasDerivAt_const (0 : ℂ) (f x - 150 * z ^ 2)).add (hquad.const_mul (150 : ℂ))
    simp at h
    convert h using 1 <;> ring
  change fderiv ℝ f x d = _
  rw [hf.fderiv_restrictScalars ℝ]
  exact hcomp.unique hpoly

/-- In the actual finite chart, the covering-coordinate numerator is
the exterior derivative of a contracted simple pole, with the factor
from the witness equation's chosen scaling. -/
theorem witnessCoveringPole_derivative_apply (x : AmbientModel)
    (hx : ambientDefiningFunction finiteEChart x ≠ 0)
    (vol : AmbientModel [⋀^Fin 5]→L[ℝ] ℂ) :
    extDeriv (fun y => (ambientDefiningFunction finiteEChart y)⁻¹ •
      vol.curryLeft (finiteWitnessFrame (Fin.last 4))) x finiteWitnessFrame =
    -300 * finiteWitnessCoverCoordinate x * (ambientDefiningFunction finiteEChart x)⁻¹ ^ 2 *
      vol finiteWitnessFrame := by
  have hf : DifferentiableAt ℝ (ambientDefiningFunction finiteEChart) x :=
    ((ambientDefiningFunction_contDiff finiteEChart ∞).differentiable (by simp) x).restrictScalars ℝ
  have hInv : DifferentiableAt ℝ (fun y => (ambientDefiningFunction finiteEChart y)⁻¹) x :=
    (differentiableAt_inv hx).comp x hf
  rw [extDeriv_smul_volumeContraction_apply hInv vol finiteWitnessFrame (Fin.last 4),
    Mumford.fderiv_inverse_apply hf hx, witness_fderiv_coverDirection]
  ring

private abbrev ChartForms (V : Opens AmbientModel) (n : ℕ) :=
  Holomorphic.DeRhamComplex.forms AmbientModel V n

private def coeff (V : Opens AmbientModel) (n : ℕ) (a : ChartForms V n) :
    OpenD.SmoothOpenForm V n :=
  (OpenEquivalence.smoothOpenManifoldEquiv V n).symm
    (Holomorphic.DeRhamComplex.inclusion AmbientModel V n a)

private theorem coeff_eq (V : Opens AmbientModel) (n : ℕ) (a : ChartForms V n) (x : V) :
    coeff V n a x = (Holomorphic.CoefficientMem.formToHolomorphicCoefficients V n a).val x := rfl

private def constantCoefficient (V : Opens AmbientModel) (n : ℕ)
    (vol : AmbientModel [⋀^Fin n]→L[ℂ] ℂ) :
    Holomorphic.CoefficientMem.holomorphicOpenCoefficients V n := by
  refine ⟨fun _ => vol.restrictScalars ℝ, ⟨?_, ?_⟩⟩
  · intro x z v
    change vol (fun i => (z : ℂ) • v i) = Bidegree.bidegreeCharacter n 0 z * vol v
    simpa [Bidegree.bidegreeCharacter] using vol.toAlternatingMap.map_smul_univ (fun _ => (z : ℂ)) v
  · apply contDiffOn_const.congr
    intro x hx
    exact OpenD.openFormExtension_apply V _ ⟨x, hx⟩

private def constantForm (V : Opens AmbientModel) (n : ℕ)
    (vol : AmbientModel [⋀^Fin n]→L[ℂ] ℂ) : ChartForms V n :=
  Holomorphic.CoefficientMem.holomorphicCoefficientsToForm V n (constantCoefficient V n vol)

private theorem coeff_constantForm (V : Opens AmbientModel) (n : ℕ)
    (vol : AmbientModel [⋀^Fin n]→L[ℂ] ℂ) (x : V) :
    coeff V n (constantForm V n vol) x = vol.restrictScalars ℝ := by
  rw [coeff_eq, constantForm, Holomorphic.CoefficientMem.formToCoefficients_coefficientsToForm]
  rfl

private def coverFunction (V : Opens AmbientModel) : C^∞⟮𝓘(ℂ, AmbientModel), V; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun x => finiteWitnessCoverCoordinate x.val,
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (Fin.last 4)).contDiff.comp
      witnessAffineToAmbientModel.symm.contDiff).contMDiff.comp contMDiff_subtype_val⟩

/-- The covering-coordinate numerator in a constant holomorphic volume
on the affine chart containing both witness singularities. -/
def finiteWitnessCoverNumerator (V : Opens AmbientModel)
    (vol : AmbientModel [⋀^Fin 5]→L[ℂ] ℂ) : ChartForms V 5 :=
  coverFunction V • constantForm V 5 vol

private theorem coeff_function_smul {V : Opens AmbientModel} {n : ℕ}
    (g : C^∞⟮𝓘(ℂ, AmbientModel), V; 𝓘(ℂ), ℂ⟯) (a : ChartForms V n) (x : V) :
    coeff V n (g • a) x = g x • coeff V n a x := by
  ext v
  rfl

private theorem coeff_pole (a : AmbientChartIndex) (n k : ℕ) (V : Opens AmbientModel)
    (η : ChartForms V n) (x : ↥(V ⊓ affineComplement a)) :
    coeff (V ⊓ affineComplement a) n (affinePoleOnOpen a n k V η) x =
      (ambientDefiningFunction a x.val)⁻¹ ^ k • coeff V n η (Opens.inclusion inf_le_left x) := by
  change coeff (V ⊓ affineComplement a) n
    ((reciprocalOnIntersection a V ^ k) • holomorphicOpenRestriction inf_le_left n η) x = _
  rw [coeff_function_smul, coeff_eq, coeff_eq]
  rw [Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback]
  rfl

private theorem coeff_d {V : Opens AmbientModel} {n : ℕ} (η : ChartForms V n) :
    coeff V (n + 1) (Holomorphic.DeRhamComplex.differential AmbientModel V n η) =
      OpenD.SmoothOpenForm.d (coeff V n η) := by
  unfold coeff
  rw [Holomorphic.DeRhamComplex.inclusion_differential, OpenEquivalence.smoothOpenManifoldEquiv_symm_d]

private theorem coeff_top_ext (V : Opens AmbientModel) (l r : ChartForms V 5)
    (h : ∀ x : V, coeff V 5 l x finiteWitnessFrame = coeff V 5 r x finiteWitnessFrame) : l = r := by
  let e : Module.Basis (Fin 5) ℂ AmbientModel :=
    (Pi.basisFun ℂ (Fin 5)).map witnessAffineToAmbientModel.toLinearEquiv
  have he : ⇑e = finiteWitnessFrame := by
    funext j
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms V 5).symm.injective
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  let b (a : ChartForms V 5) := Holomorphic.CoefficientMem.formToHolomorphicCoefficients V 5 a
  obtain ⟨l', hl⟩ := MumfordUpstream.ComplexCovectorType.exists_complexAlternating_of_pure
    ((b l).val x) ((b l).property.1 x)
  obtain ⟨r', hr⟩ := MumfordUpstream.ComplexCovectorType.exists_complexAlternating_of_pure
    ((b r).val x) ((b r).property.1 x)
  change (b l).val x v = (b r).val x v
  rw [← hl v, ← hr v]
  have hval : l' e = r' e := by
    rw [hl e, hr e, ← coeff_eq, ← coeff_eq, he]
    exact h x
  have heq : l' = r' := by
    rw [AlternatingMap.eq_smul_basis_det e l', AlternatingMap.eq_smul_basis_det e r', hval]
  rw [heq]

private theorem coveringPole_holomorphic_exact (V : Opens AmbientModel)
    (vol : AmbientModel [⋀^Fin 5]→L[ℂ] ℂ) :
    let W := V ⊓ affineComplement finiteEChart
    let η := constantForm V 4 (vol.curryLeft (finiteWitnessFrame (Fin.last 4)))
    Holomorphic.DeRhamComplex.differential AmbientModel (↥W) 4
      (affinePoleOnOpen finiteEChart 4 1 V η) =
      (-300 : ℂ) • affinePoleOnOpen finiteEChart 5 2 V (finiteWitnessCoverNumerator V vol) := by
  dsimp only
  let W := V ⊓ affineComplement finiteEChart
  let v := finiteWitnessFrame (Fin.last 4)
  let η := constantForm V 4 (vol.curryLeft v)
  let s := affinePoleOnOpen finiteEChart 4 1 V η
  change Holomorphic.DeRhamComplex.differential AmbientModel (↥W) 4 s = _
  apply coeff_top_ext
  intro x
  rw [coeff_d, OpenD.SmoothOpenForm.d_apply]
  have hloc : (coeff W 4 s).extension =ᶠ[𝓝 x.val]
      (fun y => (ambientDefiningFunction finiteEChart y)⁻¹ • (vol.restrictScalars ℝ).curryLeft v) := by
    filter_upwards [W.isOpen.mem_nhds x.property] with y hy
    rw [show (coeff W 4 s).extension y = coeff W 4 s ⟨y, hy⟩ from
      OpenD.SmoothOpenForm.extension_apply _ ⟨y, hy⟩]
    change coeff W 4 (affinePoleOnOpen finiteEChart 4 1 V η) ⟨y, hy⟩ = _
    rw [coeff_pole, coeff_constantForm, pow_one]
    rfl
  have h := congrArg (fun α : Basic.FormValue AmbientModel 5 => α finiteWitnessFrame) hloc.extDeriv_eq
  rw [h, witnessCoveringPole_derivative_apply x.val x.property.2]
  have hs (a : ChartForms W 5) : coeff W 5 ((-300 : ℂ) • a) x = (-300 : ℂ) • coeff W 5 a x :=
    congrArg (fun z : OpenD.SmoothOpenForm W 5 => z x)
      (((OpenEquivalence.smoothOpenManifoldEquiv W 5).symm.toLinearMap.comp
        (Holomorphic.DeRhamComplex.inclusion AmbientModel W 5)).map_smul (-300 : ℂ) a)
  rw [hs, coeff_pole, finiteWitnessCoverNumerator, coeff_function_smul, coeff_constantForm]
  change _ = (-300 : ℂ) * ((ambientDefiningFunction finiteEChart x.val)⁻¹ ^ 2 *
    (finiteWitnessCoverCoordinate x.val * (vol.restrictScalars ℝ) finiteWitnessFrame))
  ring

/-- The covering-coordinate numerator integrates to zero in the actual
relative Betti group of every chart neighborhood of either singularity. -/
theorem witnessCoveringPole_relativeClass_eq_zero (V : Opens AmbientModel)
    (vol : AmbientModel [⋀^Fin 5]→L[ℂ] ℂ) :
    chartHolomorphicTopClass finiteEChart V
      (affinePoleOnOpen finiteEChart 5 2 V (finiteWitnessCoverNumerator V vol)) = 0 := by
  let η := constantForm V 4 (vol.curryLeft (finiteWitnessFrame (Fin.last 4)))
  have h := chartHolomorphicTopClass_exact finiteEChart V (affinePoleOnOpen finiteEChart 4 1 V η)
  rw [Holomorphic.DeRhamComplex.complex_d] at h
  change chartHolomorphicTopClass finiteEChart V
    (Holomorphic.DeRhamComplex.differential AmbientModel (↥(V ⊓ affineComplement finiteEChart)) 4
      (affinePoleOnOpen finiteEChart 4 1 V η)) = 0 at h
  rw [coveringPole_holomorphic_exact V vol] at h
  change chartHolomorphicTopClassLinear finiteEChart V ((-300 : ℂ) • _) = 0 at h
  rw [map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem witnessCoveringPole_relativeGerm_eq_zero {x : AmbientModel} (V : Opens AmbientModel) (hx : x ∈ V)
    (vol : AmbientModel [⋀^Fin 5]→L[ℂ] ℂ) :
    chartPoleNumeratorRelativeGerm finiteEChart 2 x
      (TopCat.Presheaf.germ (X := TopCat.of AmbientModel) (modelHolomorphicFormsPresheaf 5)
        V x hx (finiteWitnessCoverNumerator V vol)) = 0 := by
  rw [chartPoleNumeratorRelativeGerm_germ, witnessCoveringPole_relativeClass_eq_zero, _root_.map_zero]

/-- The covering-coordinate double pole dies in the actual ambient
relative cochain stalk at each witness singularity. -/
theorem witnessCoveringPole_ambientCochainGerm_eq_zero (i : Fin 2) (V : Opens AmbientModel)
    (hV : compactWitnessAmbientSingularPoint i ∈ chartAmbientImage finiteEChart V)
    (vol : AmbientModel [⋀^Fin 5]→L[ℂ] ℂ) :
    chartRelativeClassToWitnessCochainStalk i finiteEChart V hV
      (chartHolomorphicTopClass finiteEChart V
        (affinePoleOnOpen finiteEChart 5 2 V (finiteWitnessCoverNumerator V vol))) = 0 := by
  rw [witnessCoveringPole_relativeClass_eq_zero, _root_.map_zero]

#print axioms extDeriv_smul_volumeContraction_apply
#print axioms witnessCoveringPole_derivative_apply
#print axioms witnessCoveringPole_relativeClass_eq_zero
#print axioms witnessCoveringPole_relativeGerm_eq_zero
#print axioms witnessCoveringPole_ambientCochainGerm_eq_zero

end

end MumfordUpstream.CubicAmbientTopology
