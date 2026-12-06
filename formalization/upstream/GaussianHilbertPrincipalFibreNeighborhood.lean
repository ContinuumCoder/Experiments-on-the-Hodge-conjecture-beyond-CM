import MumfordUpstream.EtalePolynomialFibreNeighborhood
import MumfordUpstream.GaussianHilbertRelativeAmbient

/-! The fibre of an actual Hilbert multisection is cut by its
polynomial parameter on an open neighborhood of the chosen sheet. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.PolynomialFibrePrincipalOpen
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev V (g : ℂ[X]) : (Spec (.of ℂ[X])).Opens := PrimeSpectrum.basicOpen g

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev T := hilbertMultisectionSource H G R (V g)
private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)

variable (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)

private abbrev N := relativeProductOpen D.parameter Y.parameter
  (Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange)
private abbrev q := hilbertRelativeAmbientProjection Y H G R g D

include D in
private theorem hilbertMultisectionMap_etale : Etale (ν Y H G R g).left := by
  let a := (k g).left
  let b := (ν Y H G R g).left
  let f := D.parameter.left
  let h := D.paramPullback.flip
  let e : Arrow.mk b ≅ Arrow.mk (pullback.snd f a) :=
    Arrow.isoMk h.isoPullback (Iso.refl _) (by
      change h.isoPullback.hom ≫ pullback.snd f a = b ≫ 𝟙 _
      rw [Category.comp_id, h.isoPullback_hom_snd])
  have hEtale : Etale (f ∣_ a.opensRange) := by
    change Etale (D.parameter.left ∣_ (k g).left.opensRange)
    rw [hilbertCoverBaseInclusion_principalRange g]
    exact D.etale
  exact (MorphismProperty.arrow_mk_iso_iff (P := @Etale)
    (morphismRestrictOpensRange f a ≪≫ e.symm)).mp hEtale

private abbrev f := (ν Y H G R g).left ≫ (V g).ι

include D in
theorem gaussianHilbertMultisectionLine_flat : Flat (f Y H G R g) := by
  let : Etale (ν Y H G R g).left := hilbertMultisectionMap_etale Y H G R g D
  infer_instance

/-- On the exact relative product over a chosen Hilbert sheet, the compact
smooth fibre remains the polynomial fibre of the indicated algebraic open. -/
theorem exists_gaussianHilbertPrincipalFibreNeighborhood
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
      (gaussianPrincipalParameterOpen g).opensRange)
    (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (T Y H G R g))
    (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) =
      finiteParameterPoint c) :
    let i := (gaussianRelativeProductSheet Y g c hc M D.parameter
      (schemeComplexPoints.map D.immersion t) ht).left
    ∃ (U : (T Y H G R g).left.Opens) (j : M.F.toOver.left ⟶ ((q Y H G R g D) ⁻¹ᵁ U).toScheme),
      j ≫ ((q Y H G R g D) ⁻¹ᵁ U).ι = i ∧
      IsPullback j M.F.toOver.hom
        (((q Y H G R g D) ∣_ U) ≫ U.ι ≫ f Y H G R g) (evalPoint c) := by
  intro i
  let : Etale (ν Y H G R g).left := hilbertMultisectionMap_etale Y H G R g D
  let : Etale (f Y H G R g) := inferInstanceAs (Etale ((ν Y H G R g).left ≫ (V g).ι))
  let : IsOpenImmersion finiteParameterChartOver.left :=
    OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  have he : t.left ≫ f Y H G R g = evalPoint c := by
    apply (cancel_mono finiteParameterChartOver.left).mp
    have ht' := congrArg Over.Hom.left ht
    have hD := congrArg Over.Hom.left D.paramCommutes
    change (t.left ≫ D.immersion.left) ≫ D.parameter.left = (finiteParameterPoint c).left at ht'
    change D.immersion.left ≫ D.parameter.left = (ν Y H G R g).left ≫ (k g).left at hD
    change (t.left ≫ ((ν Y H G R g).left ≫ (V g).ι)) ≫ finiteParameterChartOver.left =
      gaussianFiniteFamilyPoint c ≫ finiteParameterChartOver.left
    rw [Category.assoc, Category.assoc, ← show (k g).left = (V g).ι ≫ finiteParameterChartOver.left from rfl,
      ← hD, ← Category.assoc, ht', gaussianFiniteFamilyPoint_over]
  have h := (gaussianHilbertRelativeSheet_isPullback Y H G R g D c hc M t ht).flip
  exact exists_principalFibreNeighborhood (f Y H G R g) t.left he (q Y H G R g D) i M.F.toOver.hom h

#print axioms exists_gaussianHilbertPrincipalFibreNeighborhood
#print axioms gaussianHilbertMultisectionLine_flat

end

end MumfordUpstream.GaussianWeierstrassGraphComparison

