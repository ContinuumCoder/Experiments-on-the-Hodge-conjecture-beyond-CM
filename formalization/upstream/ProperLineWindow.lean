import MumfordUpstream.StratifiedProductOpenBase
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Complex.Basic

/-! A proper map to a parameter window supplies all proper restrictions used by the marked flow. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open CategoryTheory Set Topology TopologicalSpace
open MumfordUpstream.StratifiedProductFiber

noncomputable section

variable {M : Type} [TopologicalSpace M]

/-- Viewing the proper projection into an open window as a map to the
whole complex line preserves properness after restriction to any smaller open. -/
theorem openBaseProjection_proper_of_window (N : Opens ℂ) (g : M → N) (hg : IsProperMap g)
    (O : Opens ℂ) (hO : O ≤ N) :
    IsProperMap (openBaseProjection (TopCat.ofHom ⟨fun z => (g z).val,
      continuous_subtype_val.comp hg.continuous⟩) O) := by
  let f : TopCat.of M ⟶ TopCat.of ℂ := TopCat.ofHom ⟨fun z => (g z).val,
    continuous_subtype_val.comp hg.continuous⟩
  let i : O → N := fun z => ⟨z.val,hO z.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let a := openBaseProjection f O
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨a.hom.continuous,?_⟩
  intro K hK
  let j : ↥(f ⁻¹' (O : Set ℂ)) → M := Subtype.val
  have hEq : j '' (a ⁻¹' K) = g ⁻¹' (i '' K) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨a y,hy,Subtype.ext rfl⟩
    · rintro ⟨y,hy,he⟩
      have he' : y.val = (g x).val := congrArg Subtype.val he
      let w : ↥(f ⁻¹' (O : Set ℂ)) := ⟨x,show (g x).val ∈ O by rw [← he']; exact y.property⟩
      refine ⟨w,?_ ,rfl⟩
      change a w ∈ K
      rw [← (Subtype.ext he' : y = a w)]
      exact hy
  exact (IsEmbedding.subtypeVal (p := fun x => x ∈ f ⁻¹' (O : Set ℂ))).isCompact_iff.mpr
    (hEq.symm ▸ hg.isCompact_preimage (hK.image hi))

/-- The source of a proper map to a sigma-compact space is sigma-compact. -/
theorem sigmaCompactSpace_of_isProperMap {S : Type} [TopologicalSpace S] [SigmaCompactSpace S]
    (g : M → S) (hg : IsProperMap g) : SigmaCompactSpace M :=
  ⟨⟨fun n => g ⁻¹' compactCovering S n,fun n => hg.isCompact_preimage (isCompact_compactCovering S n),by
    rw [← preimage_iUnion,iUnion_compactCovering,preimage_univ]⟩⟩

#print axioms openBaseProjection_proper_of_window
#print axioms sigmaCompactSpace_of_isProperMap

end
end MumfordUpstream.RelativeBoundaryCoordinates
