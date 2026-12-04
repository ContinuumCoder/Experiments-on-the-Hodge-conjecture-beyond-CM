import MumfordUpstream.CubicAnalyticPoleLocalFrame

/-! # Constant coefficient frames for the analytic pole sheaf on an affine chart -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

abbrev FormFrameIndex (p : ℕ) :=
  Fin (Module.finrank ℂ (Bidegree.pureBidegreeSubmodule AmbientModel p 0))

attribute [local instance] Pure.CovectorComplexTopology.Holomorphic.pureCovectors_finiteDimensional

private def affineFormBasis (p : ℕ) :
    Module.Basis (FormFrameIndex p) ℂ (Bidegree.pureBidegreeSubmodule AmbientModel p 0) := by
  letI : Module.Free ℂ (Bidegree.pureBidegreeSubmodule AmbientModel p 0) :=
    Module.Free.of_divisionRing ℂ (Bidegree.pureBidegreeSubmodule AmbientModel p 0)
  exact Module.finBasis ℂ (Bidegree.pureBidegreeSubmodule AmbientModel p 0)

private def modelFormScalars (V : Opens AmbientModel) (p : ℕ) :
    Holomorphic.DeRhamComplex.forms AmbientModel V p ≃+
      (FormFrameIndex p → Holomorphic.FunctionPure.holomorphicFunctions V) :=
  (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms V p).symm.toAddEquiv.trans
    ((Holomorphic.FunctionPure.holomorphicPureSectionEquiv V p).toAddEquiv.trans
      (Holomorphic.SectionFrames.holomorphicSectionsBasisEquiv V (affineFormBasis p)).toAddEquiv)

set_option maxHeartbeats 850000 in
private theorem modelFormScalars_restrict {U V : Opens AmbientModel} (h : U ≤ V) (p : ℕ)
    (z : Holomorphic.DeRhamComplex.forms AmbientModel V p) :
    modelFormScalars U p (holomorphicOpenRestriction h p z) =
      fun i => Holomorphic.Restrictions.holomorphicFunctionRestrict h (modelFormScalars V p z i) := by
  change Holomorphic.SectionFrames.holomorphicSectionsBasisEquiv U (affineFormBasis p)
    (Holomorphic.FunctionPure.holomorphicPureSectionEquiv U p
      (Holomorphic.CoefficientMem.formToHolomorphicCoefficients U p (holomorphicOpenRestriction h p z))) = _
  unfold holomorphicOpenRestriction
  rw [Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback,
    Holomorphic.CoefficientRestriction.holomorphicPureSectionEquiv_restrict]
  funext i
  apply Subtype.ext
  funext x
  rfl

/-- In every open contained in an affine chart, the analytic pole
presheaf is represented by a finite free family of native holomorphic
functions on the chart preimage. -/
def localPoleScalarEquiv (a : AmbientChartIndex) (W : Opens CompactAmbient)
    (hw : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source) (p k : ℕ) :
    ambientPoleFormsOnOpen p k ∅ W ≃+
      (FormFrameIndex p → Holomorphic.FunctionPure.holomorphicFunctions (chartPreimageOpen a W)) :=
  (localPoleChartLinearEquiv a W hw p k).symm.toAddEquiv.trans (modelFormScalars (chartPreimageOpen a W) p)

def restrictPole (p k : ℕ) {W V : Opens CompactAmbient} (h : V ≤ W)
    (z : ambientPoleFormsOnOpen p k ∅ W) : ambientPoleFormsOnOpen p k ∅ V :=
  ⟨holomorphicOpenRestriction (inf_le_inf_right ambientComplement h) p z.val,
    ambientPoleFormsOnOpen_restrict p k ∅ h z⟩

set_option maxHeartbeats 1150000 in
theorem localPoleScalarEquiv_restrict (a : AmbientChartIndex) {W V : Opens CompactAmbient}
    (hw : (W : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source) (h : V ≤ W)
    (p k : ℕ) (z : ambientPoleFormsOnOpen p k ∅ W) :
    localPoleScalarEquiv a V (fun _ hy => hw (h hy)) p k (restrictPole p k h z) =
      fun i => Holomorphic.Restrictions.holomorphicFunctionRestrict
        (U := chartPreimageOpen a W) (V := chartPreimageOpen a V) (fun _ hy => h hy)
          (localPoleScalarEquiv a W hw p k z i) := by
  let hV : (V : Set CompactAmbient) ⊆ (ambientAnalyticChart a).source := fun _ hy => hw (h hy)
  let hUV : chartPreimageOpen a V ≤ chartPreimageOpen a W := fun _ hy => h hy
  let eW := localPoleChartLinearEquiv a W hw p k
  let eV := localPoleChartLinearEquiv a V hV p k
  have he : eV.symm (restrictPole p k h z) = holomorphicOpenRestriction hUV p (eW.symm z) := by
    apply eV.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change (restrictPole p k h z).val =
      (localPoleFromNumerator a V hV p k (holomorphicOpenRestriction hUV p (eW.symm z))).val
    have hr := localPoleFromNumerator_restrict a W hw p k h (eW.symm z)
    have hs := congrArg (fun x : ambientPoleFormsOnOpen p k ∅ W =>
      holomorphicOpenRestriction (inf_le_inf_right ambientComplement h) p x.val) (eW.apply_symm_apply z).symm
    exact hs.trans hr.symm
  change modelFormScalars (chartPreimageOpen a V) p (eV.symm (restrictPole p k h z)) = _
  rw [he]
  exact modelFormScalars_restrict hUV p (eW.symm z)

#print axioms localPoleScalarEquiv
#print axioms localPoleScalarEquiv_restrict

end

end MumfordUpstream.CubicAmbientTopology
