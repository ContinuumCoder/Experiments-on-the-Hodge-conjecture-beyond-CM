import MumfordUpstream.FiniteGenericSchemeDimension
import OAI.AlgebraicGeometry.Cycles.Functoriality.GenericEtale

/-! A proper generically finite map can be made finite étale over a
target open while forcing its inverse image into a specified source open. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Cycles.Functoriality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The complement of any source open containing the generic point
has closed image away from the target generic point. -/
theorem exists_finiteEtale_open_inside_source_open {S T : Scheme}
    [IsIntegral S] [IsIntegral T] (f : S ⟶ T) (g : T ⟶ Spec (.of ℂ))
    [IsProper f] [LocallyOfFinitePresentation f] [LocallyOfFiniteType g]
    (hη : f (genericPoint S) = genericPoint T)
    (hDegree : 0 < f.residueDegree (genericPoint S))
    (V : S.Opens) (hV : genericPoint S ∈ V) :
    ∃ U : T.Opens, genericPoint T ∈ U ∧
      IsFinite (f ∣_ U) ∧ Etale (f ∣_ U) ∧ f ⁻¹ᵁ U ≤ V := by
  have hdim := schemeTranscendenceDimension_eq_of_genericResidueDegree_pos f g hη hDegree
  have hFibre := GenericFiber.Construction.genericFiber_eq_singleton f g hη hdim
  obtain ⟨U₀, hU₀, hEt⟩ := GenericEtale.Construction.exists_generic_etale_open f g hη hdim
  let U : T.Opens := U₀ ⊓ ⟨(f '' (V : Set S)ᶜ)ᶜ, (f.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have hU : genericPoint T ∈ U := by
    refine ⟨hU₀, ?_⟩
    rintro ⟨s, hs, hfs⟩
    have ht : s ∈ f ⁻¹' {genericPoint T} := Set.mem_singleton_iff.mpr hfs
    rw [hFibre] at ht
    exact hs ((Set.mem_singleton_iff.mp ht).symm ▸ hV)
  have hPre : f ⁻¹ᵁ U ≤ V := by
    intro s hs
    by_contra hn
    exact hs.2 ⟨s, hn, rfl⟩
  have hSub : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U₀ := fun _ hs => hs.1
  let : Etale (f ∣_ U₀) := hEt
  let : Etale ((f ⁻¹ᵁ U₀).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  let : Etale ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [← S.homOfLE_ι hSub, Category.assoc]
    infer_instance
  let : Etale ((f ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι]
    infer_instance
  let : Etale (f ∣_ U) := Etale.of_comp (f ∣_ U) U.ι
  let : LocallyQuasiFinite (f ∣_ U) := GenericEtale.Construction.etale_locallyQuasiFinite _
  exact ⟨U, hU, IsFinite.of_isProper_of_locallyQuasiFinite _, inferInstance, hPre⟩

#print axioms exists_finiteEtale_open_inside_source_open

end
end Mumford.Betti
