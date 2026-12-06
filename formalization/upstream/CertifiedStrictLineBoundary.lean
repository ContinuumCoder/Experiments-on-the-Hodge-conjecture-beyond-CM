import MumfordUpstream.NativeLineToricBaseChange
import MumfordUpstream.CubicCertifiedStrictCenters
import MumfordUpstream.RelativeSectionPoint

/-! The corrected compact cubic over the certified branch line has the required analytic boundary charts. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "R" => CertifiedFrameRing
private abbrev A := framedCoefficients.map frameToCertified
private abbrev e := certifiedRelativeFrameEquiv
private abbrev p := certifiedRelativeCenter
private abbrev he := certifiedRelativeFrameEquiv_origin

local instance : IsNoetherianRing R := by
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (C₀ : RelativeClosedCubic A)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev r := relativeCubicStrictStructure e p he D hD A C₀
private abbrev V := relativeCubicStrictRegularOpen e p he D hD A C₀
private abbrev inc := strictTransformInclusion (M D hD).toBase C₀.inclusion (M D hD).outside

variable (d : Polynomial ℂ) (α : R →ₐ[ℂ] Localization.Away d)

private abbrev sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)
private abbrev W := relativeLineFamily d (r D hD C₀) α
private abbrev q := relativeLineFamilyProjection d (r D hD C₀) α
private abbrev U := pullback.fst (r D hD C₀) (sp α.toRingHom) ⁻¹ᵁ V D hD C₀

/-- For a single fixed pair of corrections, each actual geometric boundary
point on the certified branch line has its own pointed analytic crossing chart. -/
theorem certifiedStrictLine_hasNativeBoundaryCharts
    [IsIntegral (W D hD C₀ d α).left] [Smooth (W D hD C₀ d α).hom] [IsSeparated (W D hD C₀ d α).hom]
    (hChart : CertifiedStrictBoundaryCharts C₀ D hD)
    (hEval : ∀ t : Localization.Away d →ₐ[ℂ] ℂ,
      ∃ a : CertifiedCubicPlaneParameter, t.comp α = certifiedFrameEvalAlg a) :
    HasNativeBoundaryCharts d (q D hD C₀ d α) (U D hD C₀ d α) := by
  intro x hx
  let m := M D hD
  let ι := inc D hD C₀
  let f := r D hD C₀
  let b := pullback.fst f (sp α.toRingHom)
  let a := pullback.snd f (sp α.toRingHom)
  let z := x.left ≫ b
  let g := (z ≫ ι) ≫ m.toBase
  let y := schemeComplexPoints.map (q D hD C₀ d α) x
  let t := (affineSchemePointHomeomorph (Localization.Away d)).symm y
  have ht : affineSchemePointHomeomorph (Localization.Away d) t = y := Homeomorph.apply_symm_apply _ _
  have he' : x.left ≫ a = sp t.toRingHom := by
    have h := congrArg Over.Hom.left ht.symm
    change x.left ≫ a = (affineComplexPointsOverEquiv (Localization.Away d) t).left at h
    rwa [affineComplexPointsOverEquiv_left] at h
  obtain ⟨u,hu⟩ := hEval t
  have hcu : t.toRingHom.comp α.toRingHom = certifiedFrameEval u := congrArg AlgHom.toRingHom hu
  have hZ : z ≫ f = sp (certifiedFrameEval u) := by
    change (x.left ≫ b) ≫ f = _
    rw [Category.assoc,pullback.condition,← Category.assoc,he',← Spec.map_comp,← CommRingCat.ofHom_comp,hcu]
  have hm : g (IsLocalRing.closedPoint ℂ) ∉ m.outside := by
    intro h
    apply hx
    change x.underlying ∈ b ⁻¹ᵁ V D hD C₀
    change m.toBase (ι (b x.underlying)) ∈ m.outside
    have hxB : x.underlying = x.left (IsLocalRing.closedPoint ℂ) := by
      have hPt : (schemeComplexPoints.basePoint : PrimeSpectrum ℂ) = IsLocalRing.closedPoint ℂ :=
        Subsingleton.elim _ _
      exact congrArg (fun p₀ : PrimeSpectrum ℂ => x.left p₀) hPt
    rw [hxB]
    change m.toBase (ι (b (x.left (IsLocalRing.closedPoint ℂ)))) ∈ m.outside at h
    exact h
  have hO : (m.outside : Set (cubicRelativeAmbient R)) =
      (range (cubicRelativeSection (p 0)) ∪ range (cubicRelativeSection (p 1)))ᶜ :=
    cubicRelativeCorrectedModification_outside_carrier e p he D hD
  change g (IsLocalRing.closedPoint ℂ) ∉ (m.outside : Set (cubicRelativeAmbient R)) at hm
  rw [hO,mem_compl_iff,not_not] at hm
  obtain ⟨h,hj⟩ : ∃ j : Fin 2, g (IsLocalRing.closedPoint ℂ) ∈ range (cubicRelativeSection (p j)) :=
    hm.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  have hG : g = sp (certifiedFrameEval u) ≫ cubicRelativeSection (p h) := by
    have hg : g ≫ cubicRelativeAmbientProjection R = z ≫ f := by
      change ((z ≫ ι) ≫ m.toBase) ≫ _ = _
      rw [Category.assoc,Category.assoc]
      rfl
    rw [cubicRelativeSection_point (p h) g hj,hg,hZ]
  obtain ⟨k,Y,a₀,b₀,t₀,χ,c,ha,hb,hA,hB,hBase,hOpen,hRead,hC⟩ := hChart u h z hG
  let : Etale a₀ := ha
  let : Etale b₀ := hb
  have hOpen' := hOpen
  rw [hypersurfaceInAmbient,SpecMap_preimage_basicOpen,relativeExceptionalBoundaryEquation] at hOpen'
  have hRead' := hRead
  rw [← hcu] at hRead' hC
  exact toricNativeNormalChart_of_coefficientSpan d f α _ _ (chartExceptionalAxes k) a₀ b₀ hBase hOpen'
    x t₀ hA t he' c χ hB hRead' hC

#print axioms certifiedStrictLine_hasNativeBoundaryCharts

end
end MumfordUpstream.CubicAmbientTopology
