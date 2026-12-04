import MumfordUpstream.CubicAmbientPoleSheaf

/-! A prescribed vanishing condition on pole numerators at finitely many
points is equivalent to the corresponding germwise condition. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Analytic pole numerator test: on a neighbourhood of each point
the denominator can be cleared, and the numerator of the resulting
germ vanishes at the point if it is in the prescribed finite set. -/
def PoleNumeratorGermTest (p k : ℕ) (S : Set CompactAmbient) (W : Opens CompactAmbient)
    (ω : HolomorphicFormsOnAmbientComplementOpen W p) : Prop :=
  ∀ a x, x ∈ chartPreimageOpen a W →
    ∃ r : LocalPoleRepresentation a p k ∅ W ω x,
      ambientChartParametrization a x ∈ S →
        Holomorphic.DeRhamComplex.inclusion AmbientModel r.domain p r.numerator.val ⟨x,r.point_mem⟩ = 0

/-- The local test checks only the centre of each germ. The native
sheaf requires its numerator to vanish at every marked point in the
chosen neighbourhood. The conditions agree because the set is finite. -/
theorem ambientPoleFormsOnOpen_iff_germTest
    (p k : ℕ) (S : Set CompactAmbient) (hS : S.Finite) (W : Opens CompactAmbient)
    (ω : HolomorphicFormsOnAmbientComplementOpen W p) :
    ω ∈ ambientPoleFormsOnOpen p k S W ↔ PoleNumeratorGermTest p k S W ω := by
  constructor
  · intro h a x hx
    obtain ⟨r⟩ := h a x hx
    let r₀ : LocalPoleRepresentation a p k ∅ W ω x :=
      ⟨r.domain, r.point_mem, r.le_preimage, ⟨r.numerator.val, fun y h => False.elim h⟩, r.pullback_eq⟩
    exact ⟨r₀,fun hs => r.numerator.property ⟨x,r.point_mem⟩ hs⟩
  · intro h a x hx
    obtain ⟨r, hr⟩ := h a x hx
    let Z := (ambientChartParametrization a ⁻¹' S) \ {x}
    have hZ : Z.Finite :=
      (hS.preimage (ambientChartParametrization_isOpenEmbedding a).injective.injOn).subset sdiff_subset
    let U : Opens AmbientModel := ⟨Zᶜ, hZ.isClosed.isOpen_compl⟩
    let V := r.domain ⊓ U
    have hV : x ∈ V := ⟨r.point_mem, fun hxZ => hxZ.2 rfl⟩
    let t := r.refine V inf_le_left hV
    refine ⟨⟨V, hV, t.le_preimage, ⟨t.numerator.val, ?_⟩, t.pullback_eq⟩⟩
    intro y hy
    have hyx : y.val = x := by
      by_contra hne
      exact y.property.2 ⟨hy, hne⟩
    have hxy : Opens.inclusion (show V ≤ r.domain from inf_le_left) y = ⟨x,r.point_mem⟩ :=
      Subtype.ext hyx
    change Holomorphic.DeRhamComplex.inclusion AmbientModel V p
      (holomorphicOpenRestriction inf_le_left p r.numerator.val) y = 0
    change Holomorphic.DeRhamComplex.inclusion AmbientModel V p
      (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion inf_le_left)
        (contMDiff_inclusion inf_le_left) p r.numerator.val) y = 0
    rw [Holomorphic.HolomorphicPullback.pullback_inclusion,
      OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm.pullback_apply, hxy,
      hr (show ambientChartParametrization a x ∈ S from hyx ▸ hy)]
    rfl

#print axioms ambientPoleFormsOnOpen_iff_germTest

end
end MumfordUpstream.CubicAmbientTopology

