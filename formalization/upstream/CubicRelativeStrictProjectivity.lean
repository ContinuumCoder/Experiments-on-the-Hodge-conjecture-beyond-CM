import MumfordUpstream.CubicRelativeAmbientIntegral
import MumfordUpstream.CubicRelativeAmbientProjectivity
import MumfordUpstream.CubicRelativeStrictCenterSmooth
import MumfordUpstream.RelativeTwoSectionGlobalBlowup
import MumfordUpstream.RelativeBlowupSegreEmbedding

/-! One relative projective embedding of the actual compact strict cubic family. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open CubicAlgebraicFormsModel CubicAlgebraicAmbient
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open MumfordUpstream.RelativeProjectiveBlowup

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8500

variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsNoetherianRing R]

private abbrev P := RelativeNewtonCoordinates R

variable (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
  (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
  (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := cubicRelativeCorrectedModification e p he D hD
private abbrev σ := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

/-- The common projective embedding restricts to the strict divisor and
will induce a single ample class on the marked family. -/
theorem exists_relativeCubicStrict_projectiveEmbedding
    (hOut : ((M e p he D hD).outside : Set (cubicRelativeAmbient R)).Nonempty)
    (A : CubicCoefficients R) (Z : RelativeClosedCubic A) :
    ∃ (n : ℕ) (j : strictTransformScheme (M e p he D hD).toBase Z.inclusion (M e p he D hD).outside ⟶
      pullback (projectiveSpaceToBase n) (σ (R := R))),
      IsClosedImmersion j ∧ j ≫ pullback.snd _ _ = relativeCubicStrictStructure e p he D hD A Z := by
  let X := cubicRelativeAmbient R
  let π := cubicRelativeAmbientProjection R
  let U := cubicRelativeFiniteAffineEmbedding R
  let K (j : Fin 2) := relativeFramedCenter (e j) (D j)
  let ev (j : Fin 2) := eval (p j)
  have hEv (j : Fin 2) : Function.Surjective (ev j) := fun r => ⟨C r,eval_C r⟩
  have hSec (j : Fin 2) : Spec.map (CommRingCat.ofHom (ev j)) ≫ U ≫ π = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (eval (p j))) ≫ U ≫ π = 𝟙 _
    rw [cubicRelativeFiniteAffineEmbedding_over]
    change Spec.map (CommRingCat.ofHom (eval (p j))) ≫ Spec.map (CommRingCat.ofHom (C : R →+* P (R := R))) = 𝟙 _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    have h : (eval (p j)).comp (C : R →+* P (R := R)) = RingHom.id R := RingHom.ext eval_C
    rw [h,show CommRingCat.ofHom (RingHom.id R) = 𝟙 (CommRingCat.of R) from rfl,Spec.map_id]
  have hK (j : Fin 2) : (RingHom.ker (ev j))^90 ≤ K j ∧ K j ≤ RingHom.ker (ev j) :=
    relativeFramedCenter_bounds (e j) (p j) (he j) (D j) (hD j)
  let : IsIntegral X := cubicRelativeAmbient_isIntegral R
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let : LocallyOfFiniteType (σ (R := R)) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨hJ,F,hF⟩ := relativeTwoSectionModification_is_globalBlowup U π ev hEv hSec K 90 (by decide) hK hOut
  obtain ⟨L⟩ := CubicAmbientScroll.cubicAmbient_projectivePresentation
  obtain ⟨i,hi,hiπ⟩ := exists_cubicRelativeAmbient_closedProjective R L
  let : IsClosedImmersion i := hi
  obtain ⟨n,j,hj,hjπ⟩ := exists_globalBlowup_relativeProjectiveEmbedding π L.ambientDimension i hiπ _ hJ
  let : IsClosedImmersion j := hj
  let d := strictTransformInclusion (M e p he D hD).toBase Z.inclusion (M e p he D hD).outside
  let : IsClosedImmersion d := inferInstanceAs
    (IsClosedImmersion (strictTransformInclusion (M e p he D hD).toBase Z.inclusion (M e p he D hD).outside))
  refine ⟨n,d ≫ F.hom ≫ j,inferInstance,?_⟩
  change (d ≫ F.hom ≫ j) ≫ pullback.snd _ _ = d ≫ (M e p he D hD).toBase ≫ π
  rw [Category.assoc,Category.assoc,hjπ,← Category.assoc F.hom,hF]
  rfl

#print axioms exists_relativeCubicStrict_projectiveEmbedding

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
