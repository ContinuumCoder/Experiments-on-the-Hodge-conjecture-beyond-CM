import MumfordUpstream.CubicWitnessCommonComplexBase
import MumfordUpstream.AlgebraicExteriorOpenRestriction
import MumfordUpstream.ModuleOpenHartogsTransport

/-! Ordinary algebraic exterior forms on the compact witness ambient
extend uniquely across the two removed points. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev S := Spec (CommRingCat.of NewtonAmbientRing)
private abbrev Z := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)))

/-- The actual compact ambient exterior module is the pushforward
of its restriction away from the two centers. -/
theorem witnessAmbientExterior_restrictUnit_isIso (q : ℕ) :
    IsIso ((Scheme.Modules.restrictAdjunction witnessModelOutside.ι).unit.app
      (exteriorModuleSheaf cubicAmbientOverComplex q)) := by
  let X := cubicAmbientScheme
  let D := witnessModelOutside
  let M := exteriorModuleSheaf cubicAmbientOverComplex q
  let η := (Scheme.Modules.restrictAdjunction D.ι).unit.app M
  let j := witnessFiniteAffineEmbedding
  let A := j.opensRange
  let jZ : Z ⟶ cubicAmbientOverComplex := Over.homMk j witnessFiniteAffineEmbedding_structure
  let : IsOpenImmersion jZ.left := inferInstanceAs (IsOpenImmersion witnessFiniteAffineEmbedding)
  let e := Exterior.OpenSheaf.exteriorOpenSheafIso jZ q
  let : IsIso ((Scheme.Modules.restrictAdjunction (j ⁻¹ᵁ D).ι).unit.app
      (exteriorModuleSheaf Z q)) := witnessFiniteAffine_exterior_restrictUnit_isIso q
  let ηAff := (Scheme.Modules.restrictAdjunction (j ⁻¹ᵁ D).ι).unit.app (M.restrict j)
  let : IsIso ηAff := moduleRestrict_unit_isIso_of_iso (j ⁻¹ᵁ D) e
  have hA : IsIso ((Scheme.Modules.restrictFunctor A.ι).map η) := by
    apply moduleMap_restrict_isIso_of_apps
    intro U hU
    apply (moduleRestrict_unit_application_bijective_iff D M U).mpr
    let W := j ⁻¹ᵁ U
    have he : j ''ᵁ W = U := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hU]
    have hb := (moduleRestrict_unit_application_bijective_iff (j ⁻¹ᵁ D) (M.restrict j) W).mp
      (ConcreteCategory.bijective_of_isIso
        ((SheafOfModules.evaluation S.ringCatSheaf (op W)).map ηAff))
    have h := moduleRestriction_bijective_of_openImage j D M W hb
    rwa [he] at h
  have hD : IsIso ((Scheme.Modules.restrictFunctor D.ι).map η) := by
    apply moduleMap_restrict_isIso_of_apps
    intro U hU
    apply (moduleRestrict_unit_application_bijective_iff D M U).mpr
    let i := eqToIso (inf_eq_right.mpr hU)
    have hi : (homOfLE (inf_le_right : D ⊓ U ≤ U)) = i.hom := Subsingleton.elim _ _
    change Function.Bijective (M.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op)
    rw [hi]
    exact ConcreteCategory.bijective_of_isIso (M.presheaf.map i.hom.op)
  apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally η
  intro x
  by_cases hx : x ∈ D
  · exact ⟨D, hx, (Power.Nonvanishing.isIso_restrict_map_iff D.ι η).mp hD⟩
  · have hxA : x ∈ A := by
      by_contra hn
      apply hx
      by_contra h
      apply hn
      have hP : x ∈ witnessCompactPoints := by simpa [D, witnessModelOutside] using h
      obtain ⟨k, rfl⟩ := hP
      exact ⟨witnessFinitePoint k, rfl⟩
    exact ⟨A, hxA, (Power.Nonvanishing.isIso_restrict_map_iff A.ι η).mp hA⟩

#print axioms witnessAmbientExterior_restrictUnit_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
