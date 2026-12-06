import MumfordUpstream.CubicCertifiedStrictCenters
import MumfordUpstream.RelativeSectionPoint
import MumfordUpstream.ScalarStrictBoundaryDensity
import MumfordUpstream.CubicDenseCompactModel

/-! Density for the actual regular cubic open in every certified scalar
strict transform, before choosing its complex manifold structure. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open CubicWitnessFiniteAffineAmbient CubicAlgebraicAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option maxRecDepth 10000

local notation "R" => CertifiedFrameRing
private abbrev C := framedCoefficients.map frameToCertified
private abbrev p (q : CertifiedCubicPlaneParameter) := Spec.map (CommRingCat.ofHom (certifiedFrameEval q))

local instance : IsNoetherianRing R := by
  letI : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

variable (Z : RelativeClosedCubic C) (D : Fin 2 → Fin 4 → BranchPolynomial R)
  (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev j := strictTransformInclusion (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev f := relativeCubicStrictStructure certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z
private abbrev U := relativeCubicStrictRegularOpen certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z

theorem certifiedScalarStrict_regularOpen_dense (hCharts : CertifiedStrictBoundaryCharts Z D hD)
    (q : CertifiedCubicPlaneParameter) :
    Dense (pullback.fst (f Z D hD) (p q) ⁻¹ᵁ U Z D hD :
      Set ↥(pullback (f Z D hD) (p q))) := by
  let a := pullback.fst (f Z D hD) (p q)
  let b := pullback.snd (f Z D hD) (p q)
  let W := a ⁻¹ᵁ U Z D hD
  let Y := Over.mk b
  let : LocallyOfFiniteType Y.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (f Z D hD) (p q)))
  apply schemeOpen_dense_of_complexPoint_closures Y W
  intro x hx
  let cp : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
  let z := x.left ≫ a
  let m := M D hD
  let z₀ := (z ≫ j Z D hD) ≫ m.toBase
  let s := cubicRelativeAmbientProjection R
  have hBase : z ≫ f Z D hD = p q := by
    have h := x.w
    change x.left ≫ b = 𝟙 _ at h
    change (x.left ≫ a) ≫ f Z D hD = p q
    rw [Category.assoc,pullback.condition,← Category.assoc,h,Category.id_comp]
  have hZ : z₀ ≫ s = p q := by
    change ((z ≫ j Z D hD) ≫ m.toBase) ≫ s = p q
    rw [Category.assoc,Category.assoc]
    exact hBase
  have hOut : (m.outside : Set (cubicRelativeAmbient R)) =
      (range (cubicRelativeSection (certifiedRelativeCenter 0)) ∪
        range (cubicRelativeSection (certifiedRelativeCenter 1)))ᶜ :=
    cubicRelativeCorrectedModification_outside_carrier certifiedRelativeFrameEquiv certifiedRelativeCenter
      certifiedRelativeFrameEquiv_origin D hD
  have hxPt : x.underlying = x.left cp := by
    exact congrArg (fun z : ↥(Spec (.of ℂ)) => x.left z) (Subsingleton.elim _ _)
  have hX : z₀ cp ∉ m.outside := by
    rw [hxPt] at hx
    exact hx
  have hExceptional : z₀ cp ∈ range (cubicRelativeSection (certifiedRelativeCenter 0)) ∪
      range (cubicRelativeSection (certifiedRelativeCenter 1)) := by
    have h := hX
    change z₀ cp ∉ (m.outside : Set (cubicRelativeAmbient R)) at h
    rwa [hOut,Set.mem_compl_iff,not_not] at h
  have hit (i : Fin 2) (hi : z₀ cp ∈ range (cubicRelativeSection (certifiedRelativeCenter i))) :
      x.left cp ∈ closure (W : Set ↥(pullback (f Z D hD) (p q))) := by
    have hs := cubicRelativeSection_point (certifiedRelativeCenter i) z₀ hi
    rw [hZ] at hs
    obtain ⟨k,T,l,r,t,χ,c,hl,hr,ht,ht',hF,hU,hχ,hC⟩ := hCharts q i z hs
    let : Etale l := hl
    let : Etale r := hr
    exact scalarBoundary_point_mem_closure_of_etale (f Z D hD) (certifiedFrameEval q)
      x.left x.w (U Z D hD) _ k l r t χ c ht ht' hF hU hχ hC
  have hx' := hExceptional.elim (hit 0) (hit 1)
  refine ⟨Y.left,𝟙 _, x.left cp,?_,hx'⟩
  change x.left cp = x.underlying
  exact hxPt.symm

#print axioms certifiedScalarStrict_regularOpen_dense

end
end MumfordUpstream.CubicAmbientTopology
