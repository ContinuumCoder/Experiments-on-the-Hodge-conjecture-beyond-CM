import MumfordUpstream.CubicRelativeAffineDivisor
import MumfordUpstream.StrictTransformAffineChart
import Mumford.CubicNativeStrictSaturation
import OAI.AlgebraicGeometry.Resolution.Blowups.ExceptionalIdeal

/-! The global strict transform restricts to the localized equation on each original affine Rees chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.Resolution.Blowups Blowup.Charts.Construction
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 260000

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R]
private abbrev P := RelativeNewtonCoordinates R

variable (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
variable (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := cubicRelativeCorrectedModification e p he D hD
private abbrev I := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)

abbrev relativeCubicReesRing (a : I e D) := blowupChart (I e D) a

abbrev relativeCubicReesConstants (a : I e D) := blowupChartConstants (I e D) a

abbrev relativeCubicReesBoundary (a : I e D) := relativeCubicReesConstants e D a a.val

def relativeCubicReesChart (a : I e D) : Spec (CommRingCat.of (relativeCubicReesRing e D a)) ⟶ (M e p he D hD).globalModel :=
  Proj.awayι (ReesGrading.Construction.reesGrade (I e D)) (reesGenerator (I e D) a)
    (reesGenerator_mem (I e D) a) one_pos ≫ (M e p he D hD).localInclusion

instance (a : I e D) : IsOpenImmersion (relativeCubicReesChart e p he D hD a) := by
  unfold relativeCubicReesChart
  infer_instance

theorem relativeCubicReesChart_over (a : I e D) :
    relativeCubicReesChart e p he D hD a ≫ (M e p he D hD).toBase =
      Spec.map (CommRingCat.ofHom (relativeCubicReesConstants e D a)) ≫ cubicRelativeFiniteAffineEmbedding R := by
  let m := M e p he D hD
  unfold relativeCubicReesChart
  rw [Category.assoc,m.modelInclusion_toBase false]
  change _ ≫ (ReesGrading.Construction.affineBlowupToSpec (I e D) ≫ cubicRelativeFiniteAffineEmbedding R) = _
  rw [← Category.assoc]
  exact congrArg (· ≫ cubicRelativeFiniteAffineEmbedding R) (affineBlowup_chart_structureMap _ a)

theorem relativeCubicReesChart_outside (a : I e D) :
    (relativeCubicReesChart e p he D hD a ≫ (M e p he D hD).toBase) ⁻¹ᵁ (M e p he D hD).outside =
      PrimeSpectrum.basicOpen (relativeCubicReesBoundary e D a) := by
  have hU : cubicRelativeFiniteAffineEmbedding R ⁻¹ᵁ (M e p he D hD).outside = affineCenterComplement (I e D) := by
    unfold M cubicRelativeCorrectedModification
    apply relativeTwoSectionModification_outside
  rw [relativeCubicReesChart_over,Scheme.Hom.comp_preimage,hU]
  ext x
  change (¬ (I e D) ≤ x.asIdeal.comap (relativeCubicReesConstants e D a)) ↔ relativeCubicReesBoundary e D a ∉ x.asIdeal
  rw [← Ideal.map_le_iff_le_comap,ExceptionalIdeal.Construction.blowupChart_extendedIdeal,Ideal.span_singleton_le_iff_mem]

private theorem relativeCubicReesTotal_isPullback (A : CubicCoefficients R) (C : RelativeClosedCubic A) (a : I e D) :
    let m := (M e p he D hD).toBase
    let j := relativeCubicReesChart e p he D hD a
    let g := relativeCubicReesConstants e D a (relativeFiniteDivisorEquation A)
    ∃ l : Spec (CommRingCat.of (hypersurfaceRing g)) ⟶ pullback m C.inclusion,
      IsPullback l (hypersurfaceInAmbient g) (pullback.fst m C.inclusion) j := by
  dsimp only
  let c := relativeCubicReesConstants e D a
  let B := relativeCubicReesRing e D a
  let : Algebra (P (R := R)) B := c.toAlgebra
  let J := relativeFiniteDivisorIdeal A
  let g := c (relativeFiniteDivisorEquation A)
  let q := Spec.map (CommRingCat.ofHom c)
  let m := (M e p he D hD).toBase
  let j := relativeCubicReesChart e p he D hD a
  let d := relativeFiniteDivisorToChart A ≫ C.chart false
  have hI : J.map c = Ideal.span {g} := by rw [Ideal.map_span,Set.image_singleton]
  have K : ∃ l : Spec (CommRingCat.of (B ⧸ J.map c)) ⟶ Spec (CommRingCat.of (P (R := R) ⧸ J)),
      IsPullback l (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J.map c))))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) q :=
    ⟨_,Affine.QuotientBaseChange.Construction.affineQuotient_baseChange_isPullback (S := B) J⟩
  rw [hI] at K
  obtain ⟨v,hv⟩ := K
  have H : IsPullback (v ≫ d) (hypersurfaceInAmbient g) C.inclusion (j ≫ m) := by
    rw [relativeCubicReesChart_over]
    exact hv.paste_horiz (relativeClosedCubic_affine_isPullback C).flip
  exact ⟨_,H.of_right' (IsPullback.of_hasPullback m C.inclusion).flip⟩

/-- The localized affine total transform computes the compact strict ideal
in each original Rees chart, before passing to the relative Newton charts. -/
theorem relativeCubicReesStrict_kernel [IsNoetherianRing R] (A : CubicCoefficients R) (C : RelativeClosedCubic A) (a : I e D) :
    let m := M e p he D hD
    let j := relativeCubicReesChart e p he D hD a
    let g := relativeCubicReesConstants e D a (relativeFiniteDivisorEquation A)
    (strictTransformInclusion m.toBase C.inclusion m.outside).ker.comap j =
      (hypersurfaceOpenInAmbient g (relativeCubicReesBoundary e D a)).ker := by
  dsimp only
  let m := M e p he D hD
  let d := C.inclusion
  let v := pullback.fst m.toBase d
  let g := relativeCubicReesConstants e D a (relativeFiniteDivisorEquation A)
  let : IsProper m.toBase := cubicRelativeCorrectedModification_proper e p he D hD
  let : IsLocallyNoetherian (cubicRelativeAmbient R) := LocallyOfFiniteType.isLocallyNoetherian (cubicRelativeAmbientProjection R)
  let : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  let : IsClosedImmersion d := C.closed
  let : IsClosedImmersion v := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase d))
  let : IsLocallyNoetherian (pullback m.toBase d) := LocallyOfFiniteType.isLocallyNoetherian v
  let : QuasiCompact (strictTransformParameter m.toBase d m.outside) := inferInstanceAs
    (QuasiCompact ((strictTransformOffOpen m.toBase d m.outside).ι ≫ v))
  obtain ⟨l,hl⟩ := relativeCubicReesTotal_isPullback e p he D hD A C a
  exact strictTransform_affine_kernel _ _ _ _ _ _ l hl (relativeCubicReesChart_outside e p he D hD a)

#print axioms relativeCubicReesChart_outside
#print axioms relativeCubicReesStrict_kernel

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
