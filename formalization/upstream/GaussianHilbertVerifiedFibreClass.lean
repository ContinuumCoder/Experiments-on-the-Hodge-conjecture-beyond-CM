import MumfordUpstream.FlatFibreBettiFromPrincipalOpen
import MumfordUpstream.GaussianHilbertPrincipalFibreNeighborhood
import MumfordUpstream.GaussianHilbertSurfaceCycle
import MumfordUpstream.CurveHilbertFibreClass
import MumfordUpstream.GaussianHilbertSurfaceCycle
import MumfordUpstream.CurveHilbertFibreClass

/-! Native Betti specialization on the actual Gaussian Hilbert
multisection, using its principal affine-line neighborhood. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.FlatFibreBettiFromPrincipalOpen
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev V (g : ℂ[X]) : (Spec (.of ℂ[X])).Opens := PrimeSpectrum.basicOpen g
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev Q := ModuleCat.of ℚ ℚ

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)
private abbrev T := hilbertMultisectionSource H G R (V g)
variable (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)
private abbrev X := relativeProductOpen D.parameter Y.parameter (Y.parameter.left ⁻¹ᵁ S g)
private abbrev I := hilbertRelativeIdeal Y H G R g D

variable [IsIntegral (X Y H G R g D).left] [Smooth (X Y H G R g D).hom]
  [IsNoetherian (X Y H G R g D).left] [MetrizableSpace (schemeComplexPoints (X Y H G R g D))]

private theorem noetherianClosed {W : Scheme.{0}} [IsNoetherian W] (L : W.IdealSheafData) :
    IsNoetherian L.subscheme := by
  let : IsLocallyNoetherian L.subscheme := LocallyOfFiniteType.isLocallyNoetherian L.subschemeι
  let : CompactSpace L.subscheme := QuasiCompact.compactSpace_of_compactSpace L.subschemeι
  exact ⟨⟩

local instance : IsNoetherian (I Y H G R g D).subscheme :=
  noetherianClosed _

variable (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
  (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y H G R g))
  (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c)

private abbrev v := gaussianRelativeProductSheet Y g c hc M D.parameter (schemeComplexPoints.map D.immersion t) ht
private abbrev I₀ := (I Y H G R g D).comap (v Y H G R g D c hc M t ht).left
local instance : IsNoetherian (I₀ Y H G R g D c hc M t ht).subscheme := by
  let : IsNoetherian M.F.toOver.left := M.F.presentation.projective.isNoetherian
  exact noetherianClosed _

/-- On the chosen smooth sheet the Betti restriction of the flat
family cycle is the class defined by the scheme-theoretic Hilbert fibre. -/
theorem gaussianHilbertVerifiedFibreClass
    (hs : Smooth (Y.parameter.left ∣_ S g))
    (hn : 3 + 2 = TranscendenceDimension.schemeTranscendenceDimension (X Y H G R g D).hom)
    (hFibreDim : ∀ C : irreducibleComponents (I₀ Y H G R g D c hc M t ht).subscheme,
      SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm
        (componentPoint M.F.toOver (I₀ Y H G R g D c hc M t ht) C)) M.F.toOver.hom ≤ 2)
    (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter)
    (ha : a.left = (hilbertMultisectionClassifyingPoint H G R g t).left) :
    Betti.Scheme.schemeBettiMap Q 4 (v Y H G R g D c hc M t ht)
      (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass (X Y H G R g D) 3 2 hn
        (hilbertSurfaceCycle Y H G R g D)) =
      hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c) M.hilbertFibreIso M.dimension
        (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) a H.universal) := by
  let X₀ := X Y H G R g D
  let v₀ := v Y H G R g D c hc M t ht
  let I' := I Y H G R g D
  let q := hilbertRelativeAmbientProjection Y H G R g D
  let r := (ν Y H G R g).left ≫ (V g).ι
  let : Flat r := gaussianHilbertMultisectionLine_flat Y H G R g D
  let : Smooth q := hilbertRelativeAmbientOverProjection_smooth Y H G R g D hs
  let : Flat (I'.subschemeι ≫ q) := (hilbertRelativeFamily_geometry Y H G R g D).1
  let : IsIntegral M.F.toOver.left := M.F.property
  let : IsNoetherian M.F.toOver.left := M.F.presentation.projective.isNoetherian
  let : Smooth M.F.toOver.hom := M.F.presentation.smooth
  let : MetrizableSpace (schemeComplexPoints M.F.toOver) := inferInstanceAs (MetrizableSpace M.F.analyticSpace)
  obtain ⟨U, u, hu, hpb⟩ := exists_gaussianHilbertPrincipalFibreNeighborhood Y H G R g D c hc M t ht
  let j := (q ⁻¹ᵁ U).ι
  let f := (q ∣_ U) ≫ U.ι ≫ r
  have hf : f = j ≫ q ≫ r := morphismRestrict_ι_assoc q U r
  let v₁ : M.F.toOver ⟶ Over.mk (j ≫ X₀.hom) := Over.homMk u (by
    change u ≫ j ≫ X₀.hom = M.F.toOver.hom
    rw [← Category.assoc, hu, v₀.w])
  let : Flat f := hf.symm ▸ inferInstanceAs (Flat (j ≫ q ≫ r))
  let K := I'.comap j
  let w : K.subscheme ⟶ I'.subscheme := (I'.comapIso j).hom ≫ pullback.snd j I'.subschemeι
  let : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion ((I'.comapIso j).hom ≫ pullback.snd j I'.subschemeι))
  have hw : K.subschemeι ≫ j = w ≫ I'.subschemeι := by
    rw [← I'.comapIso_hom_fst j, Category.assoc, pullback.condition]
    rfl
  let : Flat (K.subschemeι ≫ f) := by
    rw [hf, ← Category.assoc, hw, Category.assoc, ← Category.assoc I'.subschemeι q r]
    infer_instance
  have dimF : 2 + 2 = TranscendenceDimension.schemeTranscendenceDimension M.F.toOver.hom :=
    M.dimension.symm.trans M.F.complexDimension_eq_transcendenceDimension
  have h := principal_fibre_class_from_open I' v₀ j v₁ hu f c hpb 2 2 hn dimF hFibreDim
  let J := (Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) a H.universal).val.comap M.hilbertFibreIso.hom
  have hI : I'.comap v₀.left = J := gaussianHilbertRelativeSheet_ideal Y H G R g D c hc M t ht a ha
  let : IsNoetherian J.subscheme := noetherianClosed _
  have hJ : subschemeCycle M.F.toOver (I'.comap v₀.left) 2 = subschemeCycle M.F.toOver J 2 := by
    congr 1
  rw [hJ] at h
  exact h

#print axioms gaussianHilbertVerifiedFibreClass

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
