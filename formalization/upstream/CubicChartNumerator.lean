import MumfordUpstream.CubicAmbientPoleGluing
import MumfordUpstream.CubicOpenPoleDifferential

/-! # Holomorphic numerators on complete affine chart domains -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev modelForms (U : Opens AmbientModel) (p : ℕ) := Holomorphic.DeRhamComplex.forms AmbientModel U p

private theorem existsUnique_modelForms_glue (p : ℕ) {ι : Type} (U : ι → Opens AmbientModel)
    (V : Opens AmbientModel) (hV : iSup U = V) (hU : ∀ i, U i ≤ V) (η : ∀ i, modelForms (U i) p)
    (h : ∀ i j, holomorphicOpenRestriction (V := U i) (U := U i ⊓ U j) inf_le_left p (η i) =
      holomorphicOpenRestriction (V := U j) (U := U i ⊓ U j) inf_le_right p (η j)) :
    ∃! g : modelForms V p, ∀ i, holomorphicOpenRestriction (hU i) p g = η i := by
  subst V
  exact Holomorphic.LocalDescent.existsUnique_holomorphicForm_glue AmbientModel AmbientModel p U η h

private theorem modelForms_ext_of_cover (p : ℕ) {ι : Type} (U : ι → Opens AmbientModel)
    (V : Opens AmbientModel) (hV : iSup U = V) (hU : ∀ i, U i ≤ V) (η ξ : modelForms V p)
    (h : ∀ i, holomorphicOpenRestriction (hU i) p η = holomorphicOpenRestriction (hU i) p ξ) : η = ξ := by
  apply (Holomorphic.CoefficientMem.holomorphicCoefficientsEquivForms V p).symm.injective
  apply Subtype.ext
  funext x
  have hx : x.val ∈ ⋃ i, (U i : Set AmbientModel) := by
    rw [← Opens.coe_iSup, hV]
    exact x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have he := congrArg (Holomorphic.CoefficientMem.formToHolomorphicCoefficients (U i) p) (h i)
  change Holomorphic.CoefficientMem.formToHolomorphicCoefficients (U i) p
      (holomorphicOpenRestriction (hU i) p η) =
    Holomorphic.CoefficientMem.formToHolomorphicCoefficients (U i) p
      (holomorphicOpenRestriction (hU i) p ξ) at he
  unfold holomorphicOpenRestriction at he
  rw [Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback,
    Holomorphic.CoefficientRestriction.formToHolomorphicCoefficients_pullback] at he
  exact congrArg (fun f : Holomorphic.CoefficientMem.holomorphicOpenCoefficients (U i) p => f.val ⟨x.val, hi⟩) he

set_option maxHeartbeats 2800000 in
/-- Every form satisfying the local pole condition has a unique holomorphic numerator
on the full preimage of the ambient domain in each affine chart. -/
theorem existsUnique_ambientChartNumerator (a : AmbientChartIndex) (p k : ℕ) (S : Set CompactAmbient)
    (W : Opens CompactAmbient) (form : ambientPoleFormsOnOpen p k S W) :
    ∃! η : vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) (chartPreimageOpen a W),
      ambientPoleChartPullback a p W (chartPreimageOpen a W) le_rfl form.val =
        affinePoleOnOpen a p k (chartPreimageOpen a W) η.val := by
  classical
  let V := chartPreimageOpen a W
  let r (x : V) := Classical.choice (form.property a x.val x.property)
  let U (x : V) := (r x).domain
  have hU (x : V) : U x ≤ V := (r x).le_preimage
  have hi : iSup U = V := by
    apply le_antisymm (iSup_le hU)
    intro x hx
    exact (le_iSup U (⟨x, hx⟩ : V)) (r ⟨x, hx⟩).point_mem
  let η (x : V) : modelForms (U x) p := (r x).numerator.val
  have hcomp (x y : V) : holomorphicOpenRestriction (V := U x) (U := U x ⊓ U y) inf_le_left p (η x) =
      holomorphicOpenRestriction (V := U y) (U := U x ⊓ U y) inf_le_right p (η y) := by
    apply affinePoleOnOpen_injective a p k (U x ⊓ U y)
    have hx := ambientPoleChartPullback_restrictChart a p W (V' := U x ⊓ U y) inf_le_left (hU x) form.val
    have hy := ambientPoleChartPullback_restrictChart a p W (V' := U x ⊓ U y) inf_le_right (hU y) form.val
    rw [(r x).pullback_eq, affinePoleOnOpen_natural a p k (V := U x ⊓ U y) (W := U x) inf_le_left] at hx
    rw [(r y).pullback_eq, affinePoleOnOpen_natural a p k (V := U x ⊓ U y) (W := U y) inf_le_right] at hy
    exact hx.symm.trans hy
  obtain ⟨g, hg, _⟩ := existsUnique_modelForms_glue p U V hi hU η hcomp
  have hvan : g ∈ vanishingFormsOnOpen p (ambientChartParametrization a ⁻¹' S) V := by
    intro x hx
    let y : U x := ⟨x.val, (r x).point_mem⟩
    apply (holomorphicOpenRestriction_eq_zero_at_iff (hU x) g y).mp
    rw [hg x]
    exact (r x).numerator.property y hx
  have hex : ambientPoleChartPullback a p W V le_rfl form.val = affinePoleOnOpen a p k V g := by
    let T (x : V) := U x ⊓ affineComplement a
    have hTV (x : V) : T x ≤ V ⊓ affineComplement a := inf_le_inf_right _ (hU x)
    have hT : iSup T = V ⊓ affineComplement a := by
      apply le_antisymm (iSup_le hTV)
      intro x hx
      exact (le_iSup T (⟨x, hx.1⟩ : V)) ⟨(r ⟨x, hx.1⟩).point_mem, hx.2⟩
    apply modelForms_ext_of_cover p T (V ⊓ affineComplement a) hT hTV
    intro x
    have hr := ambientPoleChartPullback_restrictChart a p W (hU x) (le_refl V) form.val
    rw [affinePoleOnOpen_natural a p k (hU x), hg x]
    exact hr.symm.trans (r x).pullback_eq
  refine ⟨⟨g, hvan⟩, hex, ?_⟩
  intro numerator hn
  apply Subtype.ext
  exact affinePoleOnOpen_injective a p k V (hn.symm.trans hex)

#print axioms existsUnique_ambientChartNumerator

end

end MumfordUpstream.CubicAmbientTopology
