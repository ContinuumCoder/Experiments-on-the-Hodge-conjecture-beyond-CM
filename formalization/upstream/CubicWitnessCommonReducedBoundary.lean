import MumfordUpstream.CubicWitnessCommonModification
import MumfordUpstream.EtaleReducedClosedPullback
import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.QuotientBaseChange
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Pulling back the reduced exceptional divisor of the compact model
or the reduced exceptional divisor of the Newton model gives the same
closed subscheme of the common étale chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

private theorem quotientIdeal_comap {R B : Type} [CommRing R] [CommRing B]
    (I : Ideal R) (f : R →+* B) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker.comap (Spec.map (CommRingCat.ofHom f)) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map f)))).ker := by
  letI : Algebra R B := f.toAlgebra
  exact Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap (S := B) I

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ)

abbrev compactCubicCenterIdeal : cubicAmbientScheme.IdealSheafData :=
  (witnessCompactCenterImmersion h₀ h₁ hA hdet D).ker

theorem compactCubicCenterIdeal_support (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    ((compactCubicCenterIdeal h₀ h₁ hA hdet D).support : Set cubicAmbientScheme) =
      witnessCompactPoints := by
  let i := witnessCompactCenterImmersion h₀ h₁ hA hdet D
  let : IsClosedImmersion i := witnessCompactCenterImmersion_closed h₀ h₁ hA hdet D hD
  change (i.ker.support : Set cubicAmbientScheme) = _
  rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  have hAff : Set.range (witnessAffineCenterImmersion h₀ h₁ hA hdet D) =
      Set.range witnessFinitePoint := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (witnessAffineCenterUnion h₀ h₁ hA hdet D))) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      witnessAffineCenterUnion_zeroLocus h₀ h₁ hA hdet D hD]
  change Set.range (witnessFiniteAffineEmbedding ∘ witnessAffineCenterImmersion h₀ h₁ hA hdet D) =
    Set.range (witnessFiniteAffineEmbedding ∘ witnessFinitePoint)
  rw [Set.range_comp, hAff, Set.range_comp]

theorem compactCenterIdeal_affine_comap (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    (compactCubicCenterIdeal h₀ h₁ hA hdet D).comap witnessFiniteAffineEmbedding =
      (witnessAffineCenterImmersion h₀ h₁ hA hdet D).ker := by
  let c := witnessAffineCenterImmersion h₀ h₁ hA hdet D
  let a := witnessFiniteAffineEmbedding
  letI : IsClosedImmersion (c ≫ a) := witnessCompactCenterImmersion_closed h₀ h₁ hA hdet D hD
  have H : IsPullback c (𝟙 _) a (c ≫ a) := by
    simpa using (IsPullback.of_id_snd (f := c)).paste_horiz (IsKernelPair.id_of_mono a)
  have h := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (c ≫ a) a
  rw [← H.isoPullback_inv_fst,Scheme.Hom.ker_comp_of_isIso] at h
  exact h.symm

def compactCubicExceptionalIdeal (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.IdealSheafData :=
  ((compactCubicCenterIdeal h₀ h₁ hA hdet D).comap
    (witnessCompactModification h₀ h₁ hA hdet D hD).toBase).radical

abbrev newtonCenterIdeal : ambientNewtonSpace.IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ampleMonomialIdeal))).ker

def newtonExceptionalIdeal : witnessNewtonScheme.IdealSheafData :=
  (newtonCenterIdeal.comap witnessNewtonToAmbient).radical

theorem commonNewton_reducedBoundary_comap_eq (hD : ∀ j i, (D j i).IsHomogeneous 2)
    {B : Type} [CommRing B] {Y : Scheme}
    (f g : NewtonAmbientRing →+* B) (hIdeal : (witnessAffineCenterUnion h₀ h₁ hA hdet D).map g =
      ampleMonomialIdeal.map f)
    (π : Y ⟶ Spec (CommRingCat.of B))
    (a : Y ⟶ (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel)
    (b : Y ⟶ witnessNewtonScheme)
    (hf : Etale (Spec.map (CommRingCat.ofHom f))) (hg : Etale (Spec.map (CommRingCat.ofHom g)))
    (H₁ : IsPullback a π (witnessCompactModification h₀ h₁ hA hdet D hD).toBase
      (Spec.map (CommRingCat.ofHom g) ≫ witnessFiniteAffineEmbedding))
    (H₂ : IsPullback b π witnessNewtonToAmbient (Spec.map (CommRingCat.ofHom f))) :
    (compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD).comap a = newtonExceptionalIdeal.comap b := by
  let c := compactCubicCenterIdeal h₀ h₁ hA hdet D
  let M := witnessCompactModification h₀ h₁ hA hdet D hD
  let ff : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom f)
  let gg : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom g)
  letI : IsLocallyNoetherian cubicAmbientScheme :=
    LocallyOfFiniteType.isLocallyNoetherian cubicAmbientToComplex
  letI : IsLocallyNoetherian M.globalModel := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  letI : IsLocallyNoetherian ambientNewtonSpace :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of NewtonAmbientRing)))
  letI : IsLocallyNoetherian witnessNewtonScheme := LocallyOfFiniteType.isLocallyNoetherian witnessNewtonToAmbient
  letI : Etale ff := hf
  letI : Etale gg := hg
  letI : Etale a := MorphismProperty.of_isPullback H₁.flip inferInstance
  letI : Etale b := MorphismProperty.of_isPullback H₂.flip inferInstance
  have hC : c.comap (gg ≫ witnessFiniteAffineEmbedding) = newtonCenterIdeal.comap ff := by
    rw [Scheme.IdealSheafData.comap_comp,compactCenterIdeal_affine_comap h₀ h₁ hA hdet D hD]
    have hG := quotientIdeal_comap (witnessAffineCenterUnion h₀ h₁ hA hdet D) g
    have hF := quotientIdeal_comap ampleMonomialIdeal f
    rw [hIdeal] at hG
    exact hG.trans hF.symm
  change ((c.comap M.toBase).radical).comap a = ((newtonCenterIdeal.comap witnessNewtonToAmbient).radical).comap b
  rw [← idealSheaf_radical_comap_of_etale a,← idealSheaf_radical_comap_of_etale b,
    ← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp,H₁.w,H₂.w]
  change (c.comap (π ≫ (gg ≫ witnessFiniteAffineEmbedding))).radical =
    (newtonCenterIdeal.comap (π ≫ ff)).radical
  rw [Scheme.IdealSheafData.comap_comp c π (gg ≫ witnessFiniteAffineEmbedding),
    Scheme.IdealSheafData.comap_comp newtonCenterIdeal π ff,hC]

#print axioms commonNewton_reducedBoundary_comap_eq

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
