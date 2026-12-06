import MumfordUpstream.CartierLogDifferentialSheaf
import MumfordUpstream.AffineOpenComplexStructure
import MumfordUpstream.AffineOpenSchemeIdealCoordinates
import MumfordUpstream.CubicNewtonFaceCartierChart

/-! Regular principal equations and smoothness supply the affine basis
needed for the intrinsic Cartier logarithmic differential. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic
open CubicAlgebraicDivisorOverlap
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable (Z : Over complexBase) (I : Z.left.IdealSheafData)

private abbrev R (U : Z.left.Opens) := Γ(Z.left,U)

local instance affineLogBasisComplex (U : Z.left.Opens) : Algebra ℂ (R Z U) :=
  specSectionScalarAlgebra Z.hom U

theorem regularPrincipal_restrict_affine {V U : Z.left.affineOpens} (hUV : U.1 ≤ V.1)
    (t : R Z V.1) (ht : IsRegular t) (hV : I.ideal V = Ideal.span {t}) :
    let r := Z.left.presheaf.map (homOfLE hUV).op t
    IsRegular r ∧ I.ideal U = Ideal.span {r} := by
  let ρ := Z.left.presheaf.map (homOfLE hUV).op
  have hρ : ρ.hom.Flat := by
    have hmap := HasRingHomProperty.appLE (P := @Flat) (f := 𝟙 Z.left) (by infer_instance) V U
      (show U.1 ≤ (𝟙 Z.left) ⁻¹ᵁ V.1 by simpa only [Scheme.Hom.id_preimage] using hUV)
    convert hmap using 1
    simp [Scheme.Hom.appLE, ρ]
  let : Algebra (R Z V.1) (R Z U.1) := ρ.hom.toAlgebra
  let : Module.Flat (R Z V.1) (R Z U.1) := RingHom.flat_algebraMap_iff.mp hρ
  refine ⟨Mumford.isRegular_algebraMap_of_flat ht,?_⟩
  rw [← I.map_ideal hUV, hV, Ideal.map_span, Set.image_singleton]
  rfl

private theorem affinePrincipal_ideal_pullback (U : Z.left.affineOpens)
    (t : R Z U.1) (hI : I.ideal U = Ideal.span {t}) :
    ∃ u : Spec (.of (hypersurfaceRing t)) ⟶ I.subscheme,
      IsPullback (affineDivisorSchemeInclusion (R Z U.1) t) u U.2.fromSpec I.subschemeι := by
  let a := U.2.fromSpec
  let c := I.subschemeι
  let j := affineDivisorSchemeInclusion (R Z U.1) t
  let : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let f := pullback.fst a c
  have hf : j.ker = f.ker := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]
    have h := ideal_comap_fromSpec_eq_affineQuotient U I
    rw [hI] at h
    exact h.symm
  let e := closedImmersionsIso_of_sameKernel j f hf
  have he : e.hom ≫ f = j := closedImmersionsIso_of_sameKernel_hom_inclusion _ _ _
  let u := e.hom ≫ pullback.snd a c
  refine ⟨u,(IsPullback.of_hasPullback a c).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · change f ≫ 𝟙 _ = e.inv ≫ j
    rw [Category.comp_id, ← he, e.inv_hom_id_assoc]
  · change pullback.snd a c ≫ 𝟙 _ = e.inv ≫ e.hom ≫ pullback.snd a c
    rw [Category.comp_id, e.inv_hom_id_assoc]
  · simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using (show a = U.2.fromSpec from rfl)
  · simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using (show c = I.subschemeι from rfl)

abbrev affineLogChart_of_freeDifferentials (U : Z.left.affineOpens) (t : R Z U.1)
    (ht : IsRegular t) (hI : I.ideal U = Ideal.span {t})
    [Module.Free (R Z U.1) Ω[R Z U.1⁄ℂ]] [Module.Finite (R Z U.1) Ω[R Z U.1⁄ℂ]] :
    AffineLogDifferentialChart Z I where
  U := U
  t := t
  regular := ht
  principal := hI
  frameSize := Fintype.card (Module.Free.ChooseBasisIndex (R Z U.1) Ω[R Z U.1⁄ℂ])
  frame := (Module.Free.chooseBasis (R Z U.1) Ω[R Z U.1⁄ℂ]).reindex (Fintype.equivFin _)
  unit_bijective := by
    intro q
    obtain ⟨u,hu⟩ := affinePrincipal_ideal_pullback Z I U t hI
    have h := conormalKernelUnit_bijective_of_affineCartierChart Z I.subschemeι U.2.fromSpec t ht
      (affineFromSpec_complexStructure Z U.2) u hu q
    have he : U.2.fromSpec ''ᵁ (⊤ : (Spec (R Z U.1)).Opens) = U.1 :=
      (Scheme.Hom.image_top_eq_opensRange _).trans U.2.opensRange_fromSpec
    rw [he] at h
    exact h

/-- All smooth principal Cartier charts form an open basis. -/
theorem affineLogDifferentialChart_isBasis [Smooth Z.hom]
    (hLocal : ∀ x : Z.left, ∃ V : Z.left.affineOpens, x ∈ V.1 ∧
      ∃ t : R Z V.1, IsRegular t ∧ I.ideal V = Ideal.span {t}) :
    Opens.IsBasis (Set.range (fun U : AffineLogDifferentialChart Z I => U.U.1)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨V,hxV,t,ht,hV⟩ := hLocal x
  obtain ⟨U,hUV,hxU,hUa,hFree⟩ :=
    SmoothAffineFormBasis.exists_affineFree_differentials_within Z (V.1 ⊓ W) x ⟨hxV,hx⟩
  let U₀ : Z.left.affineOpens := ⟨U,hUa⟩
  let r := Z.left.presheaf.map (homOfLE (hUV.trans inf_le_left)).op t
  obtain ⟨hr,hI⟩ := regularPrincipal_restrict_affine Z I (U := U₀) (hUV.trans inf_le_left) t ht hV
  let : Module.Free (R Z U) Ω[R Z U⁄ℂ] := hFree
  let : Algebra.Smooth ℂ (R Z U) := affineFromSpec_ringSmooth Z hUa
  let c := affineLogChart_of_freeDifferentials Z I U₀ r hr hI
  exact ⟨U,⟨c,rfl⟩,hxU,hUV.trans inf_le_right⟩

#print axioms affineLogDifferentialChart_isBasis

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
