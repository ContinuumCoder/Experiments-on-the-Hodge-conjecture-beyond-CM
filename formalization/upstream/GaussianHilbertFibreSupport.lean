import MumfordUpstream.GaussianHilbertPrincipalFibreNeighborhood
import MumfordUpstream.GaussianHilbertSurfaceCycle
import MumfordUpstream.FlatFibreSupportFromPrincipalOpen

/-! The actual Gaussian Hilbert sheet inherits its surface supports
from the dimension-three supports of the relative Hilbert cycle. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial TopologicalSpace
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.PolynomialFlatFibreFundamentalCycle
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev V (g : ℂ[X]) : (Spec (.of ℂ[X])).Opens := PrimeSpectrum.basicOpen g
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange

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
  [IsNoetherian (X Y H G R g D).left]

private theorem noetherianClosed {W : Scheme.{0}} [IsNoetherian W] (L : W.IdealSheafData) :
    IsNoetherian L.subscheme := by
  let : IsLocallyNoetherian L.subscheme := LocallyOfFiniteType.isLocallyNoetherian L.subschemeι
  let : CompactSpace L.subscheme := QuasiCompact.compactSpace_of_compactSpace L.subschemeι
  exact ⟨⟩

local instance hilbertSupportTotalNoetherian : IsNoetherian (I Y H G R g D).subscheme :=
  noetherianClosed _

variable (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
  (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y H G R g))
  (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c)

private abbrev v := gaussianRelativeProductSheet Y g c hc M D.parameter (schemeComplexPoints.map D.immersion t) ht
private abbrev I₀ := (I Y H G R g D).comap (v Y H G R g D c hc M t ht).left
local instance hilbertSupportFibreNoetherian : IsNoetherian (I₀ Y H G R g D c hc M t ht).subscheme := by
  let : IsNoetherian M.F.toOver.left := M.F.presentation.projective.isNoetherian
  exact noetherianClosed _

theorem gaussianHilbertFibre_support_specializes
    (hs : Smooth (Y.parameter.left ∣_ S g))
    (hFibreDim : ∀ C : irreducibleComponents (I₀ Y H G R g D c hc M t ht).subscheme,
      SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm
        (componentPoint M.F.toOver (I₀ Y H G R g D c hc M t ht) C)) M.F.toOver.hom ≤ 2)
    (z : SchemeDimensionCyclePoint M.F.toOver.hom 2)
    (hz : z ∈ (subschemeCycle M.F.toOver (I₀ Y H G R g D c hc M t ht) 2).support) :
    ∃ x ∈ (hilbertSurfaceCycle Y H G R g D).support, x.val ⤳ (v Y H G R g D c hc M t ht).left z.val := by
  let X₀ := X Y H G R g D
  let v₀ := v Y H G R g D c hc M t ht
  let I' := I Y H G R g D
  let q := hilbertRelativeAmbientProjection Y H G R g D
  let r := (ν Y H G R g).left ≫ (V g).ι
  let : Flat r := gaussianHilbertMultisectionLine_flat Y H G R g D
  let : Smooth q := hilbertRelativeAmbientOverProjection_smooth Y H G R g D hs
  let : Flat (I'.subschemeι ≫ q) := (hilbertRelativeFamily_geometry Y H G R g D).1
  obtain ⟨U,u,hu,hpb⟩ := exists_gaussianHilbertPrincipalFibreNeighborhood Y H G R g D c hc M t ht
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
  exact exists_totalSupport_of_principal_open_fibre_cycle_support I' v₀ j v₁ hu f c hpb 2 hFibreDim z hz

#print axioms gaussianHilbertFibre_support_specializes

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
