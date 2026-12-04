import MumfordUpstream.GaussianHilbertRelativeProduct
import MumfordUpstream.GaussianRelativeProductFibreSheet
import MumfordUpstream.GaussianAffineFibreComparison
import MumfordUpstream.GaussianHilbertSheet

/-! The actual algebraic sheet is the base change of the original
Hilbert ambient family to the selected multisection point. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev A := Spec (.of ℂ[X])
private abbrev V (g : ℂ[X]) := PrimeSpectrum.basicOpen g

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev ν := hilbertMultisectionMap H G R (V g)
private abbrev k := hilbertCoverBaseInclusion (V g)
private abbrev T := hilbertMultisectionOverAffine H G R (V g)
private abbrev Tc := hilbertMultisectionSource H G R (V g)
private abbrev X := gaussianFiniteFamily Y

variable (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)
  (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
    (gaussianPrincipalParameterOpen g).opensRange)
  (M : GaussianSmoothFibre Y c) (t : schemeComplexPoints (Tc Y H G R g))
  (ht : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c)

include ht in
private def tF : Over.mk (gaussianFiniteFamilyPoint c) ⟶ T Y H G R g :=
  Over.homMk t.left (by
    let : IsOpenImmersion finiteParameterChartOver.left :=
      OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
    apply (cancel_mono finiteParameterChartOver.left).mp
    have h₀ : t.left ≫ ((T Y H G R g).hom ≫ finiteParameterChartOver.left) =
        t.left ≫ (ν Y H G R g).left ≫ (k g).left := by
      exact congrArg (t.left ≫ ·) (Category.assoc _ _ _)
    have h₁ := congrArg Over.Hom.left ht
    change (t.left ≫ D.immersion.left) ≫ D.parameter.left = (finiteParameterPoint c).left at h₁
    have h₂ : D.immersion.left ≫ D.parameter.left = (ν Y H G R g).left ≫ (k g).left :=
      congrArg Over.Hom.left D.paramCommutes
    rw [Category.assoc,h₀,← h₂,← Category.assoc,h₁]
    exact (gaussianFiniteFamilyPoint_over c).symm)

private abbrev z := gaussianRelativeProductSheet Y g c hc M D.parameter (schemeComplexPoints.map D.immersion t) ht
private abbrev e := hilbertOpenAmbientIso Y H G R g D

private abbrev Amap := Hilbert.Functor.ambientMap (X Y) (tF Y H G R g D c t ht)

/-- On the target fibre, both ambient presentations have the same two
original projections. -/
theorem gaussianHilbertRelativeSheet_toAffine :
    (z Y H G R g D c hc M t ht).left ≫ (e Y H G R g D).inv =
      M.hilbertFibreIso.hom ≫ Amap Y H G R g D c t ht := by
  let I := e Y H G R g D
  let a := D.parameter
  let b := Y.parameter
  let W := Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
  let j := relativeProductOpenInclusion a b W
  let s := z Y H G R g D c hc M t ht
  let S := T Y H G R g
  let q := Amap Y H G R g D c t ht
  let h := hilbertOpenAmbient_isPullback Y H G R g
  apply (cancel_mono (I.hom ≫ j.left)).mp
  apply pullback.hom_ext
  · have h₁ := congrArg Over.Hom.left (gaussianRelativeProductSheet_fst Y g c hc M
      D.parameter (schemeComplexPoints.map D.immersion t) ht)
    have e₁ := hilbertOpenAmbientIso_fst Y H G R g D
    change s.left ≫ j.left ≫ pullback.fst a.left b.left =
      M.F.toOver.hom ≫ t.left ≫ D.immersion.left at h₁
    change I.hom ≫ j.left ≫ pullback.fst a.left b.left =
      Hilbert.Functor.ambientProjection (X Y) S ≫ D.immersion.left at e₁
    simp only [Category.assoc,e₁]
    have hQ : q ≫ Hilbert.Functor.ambientProjection (X Y) S =
        Hilbert.Functor.ambientProjection (X Y) (Over.mk (gaussianFiniteFamilyPoint c)) ≫ t.left := by
      change (prod.map (tF Y H G R g D c t ht) (𝟙 (X Y))).left ≫ (prod.fst : S ⨯ X Y ⟶ S).left = _
      exact congrArg Over.Hom.left (prod.map_fst _ _)
    rw [← Category.assoc q,hQ,Category.assoc,← Category.assoc M.hilbertFibreIso.hom,
      M.hilbertFibreIso_over]
    change s.left ≫ I.inv ≫ Hilbert.Functor.ambientProjection (X Y) S ≫ D.immersion.left =
      M.F.toOver.hom ≫ t.left ≫ D.immersion.left
    rw [← e₁,I.inv_hom_id_assoc]
    exact h₁
  · have h₂ := congrArg Over.Hom.left (gaussianRelativeProductSheet_snd Y g c hc M
      D.parameter (schemeComplexPoints.map D.immersion t) ht)
    have e₂ := hilbertOpenAmbientIso_snd Y H G R g D
    change s.left ≫ j.left ≫ pullback.snd a.left b.left = M.iso.hom ≫ pullback.fst b.left (finiteParameterPoint c).left at h₂
    change I.hom ≫ j.left ≫ pullback.snd a.left b.left =
      (prod.snd : S ⨯ X Y ⟶ X Y).left ≫ (gaussianAffineFamilyInclusion Y).left at e₂
    simp only [Category.assoc,e₂]
    have hQ : q ≫ (prod.snd : S ⨯ X Y ⟶ X Y).left =
        (prod.snd : Over.mk (gaussianFiniteFamilyPoint c) ⨯ X Y ⟶ X Y).left := by
      change (prod.map (tF Y H G R g D c t ht) (𝟙 (X Y))).left ≫ (prod.snd : S ⨯ X Y ⟶ X Y).left = _
      exact congrArg Over.Hom.left ((prod.map_snd _ _).trans (Category.comp_id _))
    rw [← Category.assoc q,hQ,gaussianSmoothFibreHilbertIso_totalProjection]
    change s.left ≫ I.inv ≫ (prod.snd : S ⨯ X Y ⟶ X Y).left ≫ (gaussianAffineFamilyInclusion Y).left =
      M.iso.hom ≫ pullback.fst b.left (finiteParameterPoint c).left
    rw [← e₂,I.inv_hom_id_assoc]
    exact h₂

/-- The projection to the multisection on the native relative open. -/
def hilbertRelativeAmbientProjection :
    (relativeProductOpen D.parameter Y.parameter
      (Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange)).left ⟶ (T Y H G R g).left :=
  (e Y H G R g D).inv ≫ Hilbert.Functor.ambientProjection (X Y) (T Y H G R g)

/-- The actual selected algebraic sheet is the scheme fibre of the
relative ambient over the original multisection point. -/
theorem gaussianHilbertRelativeSheet_isPullback :
    IsPullback M.F.toOver.hom (z Y H G R g D c hc M t ht).left t.left (hilbertRelativeAmbientProjection Y H G R g D) := by
  let I := e Y H G R g D
  let u := tF Y H G R g D c t ht
  let h := Hilbert.Functor.ambient_isPullback (X Y) u
  let v := (z Y H G R g D c hc M t ht).left
  let b := Hilbert.Functor.ambientProjection (X Y) (Over.mk (gaussianFiniteFamilyPoint c))
  let q := Amap Y H G R g D c t ht
  have h₀ : M.hilbertFibreIso.hom ≫ b = M.F.toOver.hom := M.hilbertFibreIso_over
  have h₁ : v ≫ I.inv = M.hilbertFibreIso.hom ≫ q := gaussianHilbertRelativeSheet_toAffine Y H G R g D c hc M t ht
  apply h.of_iso M.hilbertFibreIso.symm (Iso.refl _) I (Iso.refl _)
  · change b ≫ 𝟙 _ = M.hilbertFibreIso.inv ≫ M.F.toOver.hom
    rw [← h₀,M.hilbertFibreIso.inv_hom_id_assoc,Category.comp_id]
  · change q ≫ I.hom = M.hilbertFibreIso.inv ≫ v
    apply (cancel_mono I.inv).mp
    rw [Category.assoc,I.hom_inv_id,Category.comp_id,Category.assoc,h₁,M.hilbertFibreIso.inv_hom_id_assoc]
  · change t.left ≫ 𝟙 _ = 𝟙 _ ≫ t.left
    rw [Category.comp_id,Category.id_comp]
  · change _ ≫ 𝟙 _ = I.hom ≫ I.inv ≫ Hilbert.Functor.ambientProjection (X Y) (T Y H G R g)
    rw [I.hom_inv_id_assoc,Category.comp_id]

/-- Pulling back the relative ideal to the actual selected sheet gives
the original Hilbert fibre ideal, including its scheme multiplicities. -/
theorem gaussianHilbertRelativeSheet_ideal
    (a : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter)
    (ha : a.left = (hilbertMultisectionClassifyingPoint H G R g t).left) :
    (hilbertRelativeIdeal Y H G R g D).comap (z Y H G R g D c hc M t ht).left =
      (Hilbert.Functor.pullbackFamily (X Y) a H.universal).val.comap M.hilbertFibreIso.hom := by
  let u := tF Y H G R g D c t ht
  let v := hilbertMultisectionToComponent H G R (V g) ≫ H.componentToParameter G
  have hA : u ≫ v = a := by
    apply Over.OverMorphism.ext
    rw [ha]
    let r := hilbertMultisectionComponentOverComplex H G R g
    let s := H.componentInclusion (S := affineSchemeOver ℂ ℂ[X]) G
    change t.left ≫ (hilbertMultisectionToComponent H G R (V g)).left ≫ (H.componentToParameter G).left =
      t.left ≫ (r ≫ s).left
    rfl
  unfold hilbertRelativeIdeal
  rw [← Scheme.IdealSheafData.comap_comp,gaussianHilbertRelativeSheet_toAffine,Scheme.IdealSheafData.comap_comp]
  change (Hilbert.Functor.pullbackFamily (X Y) u (hilbertMultisectionFamily H G R (V g))).val.comap M.hilbertFibreIso.hom = _
  rw [hilbertMultisectionFamily_pullback_universal,← Hilbert.Functor.pullbackFamily_comp]
  exact congrArg (fun m => (Hilbert.Functor.pullbackFamily (X Y) m H.universal).val.comap M.hilbertFibreIso.hom) hA

#print axioms gaussianHilbertRelativeSheet_toAffine
#print axioms gaussianHilbertRelativeSheet_isPullback
#print axioms gaussianHilbertRelativeSheet_ideal

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
