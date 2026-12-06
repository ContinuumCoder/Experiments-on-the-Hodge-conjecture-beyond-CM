import MumfordUpstream.CurveHilbertDimensionBounds
import MumfordUpstream.CurveFlatFamilyFundamentalCycle
import MumfordUpstream.GaussianHilbertRelativeProduct
import MumfordUpstream.GaussianSurfaceMultisection

/-! The anchor surface gives the degree of the Hilbert polynomial, and
the native relative family and sheet schemes inherit the resulting
dimension bounds needed for refined specialization. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.FiberPolynomialBaseChange.Core
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀}
    {g : ℂ[X]} {Z₀ : DimensionCycleSupport F₀.F 2} (D : GaussianSurfaceMultisection Y F₀ g Z₀)

private abbrev B := gaussianFiniteFamilyProjectivePresentation Y
private abbrev X := gaussianFiniteFamily Y
private abbrev H := D.hilbertFamily
private abbrev V (g : ℂ[X]) : (Spec (.of ℂ[X])).Opens := PrimeSpectrum.basicOpen g
private abbrev S := hilbertMultisectionSource D.hilbertFamily D.component D.multisection (V g)
private abbrev I := hilbertMultisectionFamily D.hilbertFamily D.component D.multisection (V g)
private abbrev A := Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
private abbrev R := relativeProductOpen D.completion.parameter Y.parameter (A Y (g := g))
private abbrev J := hilbertRelativeIdeal Y D.hilbertFamily D.component D.multisection g D.completion
private abbrev q := Hilbert.Functor.familyProjection (X Y) (I Y D).val

/-- The exact universal polynomial has degree two because its
classifying pullback at the anchor is the reduced integral surface. -/
theorem gaussianHilbertPolynomial_natDegree (degree : ClassicalProjectiveHilbertDimension) :
    D.1.natDegree = 2 := by
  have hPoly := hasFiberHilbertPolynomial_pullback (B Y) D.point (H Y D).universal D.1
    (H Y D).universal_hilbertPolynomial
  rw [D.fibre] at hPoly
  have h := hilbertFamilyOfCycleSupport_natDegree degree (gaussianFiniteFamilyPoint c₀)
    F₀.hilbertFibreIso F₀.hilbertFibreIso_over Z₀ hPoly
  have hz := Z₀.dimension_add_codimension
  change TranscendenceDimension.schemeTranscendenceDimension Z₀.structureMap + 2 =
    TranscendenceDimension.schemeTranscendenceDimension F₀.F.structureMap at hz
  rw [← F₀.F.complexDimension_eq_transcendenceDimension] at hz
  rw [F₀.dimension] at hz
  exact h.trans (by omega)

private theorem rawFamily_dimLE (degree : ClassicalProjectiveHilbertDimension)
    (total : ClassicalFlatFamilySupportDimension) (t : schemeComplexPoints (S Y D)) :
    SupportsDimensionLE (q Y D ≫ (S Y D).hom) 3 := by
  let i := D.completion.immersion.left
  let : IsOpenImmersion i := D.completion.openImmersion
  let : IsIntegral D.completion.E.toOver.left := D.completion.E.property
  let : Nonempty (S Y D).left := ⟨schemeComplexPoints.underlying t⟩
  let : IsIntegral (S Y D).left := isIntegral_of_isOpenImmersion i
  let : IsIntegral (hilbertMultisectionOverAffine D.hilbertFamily D.component D.multisection (V g)).left :=
    inferInstanceAs (IsIntegral (S Y D).left)
  let : LocallyOfFiniteType (i ≫ D.completion.E.structureMap) := inferInstance
  have hi : i ≫ D.completion.E.structureMap = (S Y D).hom := D.completion.immersion.w
  let : LocallyOfFiniteType (S Y D).hom := hi ▸ (inferInstance : LocallyOfFiniteType (i ≫ D.completion.E.structureMap))
  have hm : TranscendenceDimension.schemeTranscendenceDimension (S Y D).hom = 1 :=
    hi ▸ (OpenFunctionField.schemeTranscendenceDimension_openImmersion i D.completion.E.structureMap).trans
      (D.completion.E.complexDimension_eq_transcendenceDimension.symm.trans D.completion.dimension)
  have hP := hilbertMultisectionFamily_hilbertPolynomial D.hilbertFamily D.component D.multisection (V g)
  have h := hilbertFamily_total_supportDimensionLE degree total (I Y D) hP (S Y D).hom 1 hm.le
  rw [gaussianHilbertPolynomial_natDegree Y D degree] at h
  exact h

private theorem relativeFamily_structure :
    (hilbertRelativeFamilyIso Y D.hilbertFamily D.component D.multisection g D.completion).hom ≫
      q Y D ≫ (S Y D).hom = (J Y D).subschemeι ≫ (R Y D).hom := by
  let h := Hilbert.Functor.ambientProjection (X Y) (hilbertMultisectionOverAffine D.hilbertFamily D.component
    D.multisection (V g))
  let e := hilbertOpenAmbientIso Y D.hilbertFamily D.component D.multisection g D.completion
  let v := hilbertRelativeFamilyIso Y D.hilbertFamily D.component D.multisection g D.completion
  let j := relativeProductOpenInclusion D.completion.parameter Y.parameter (A Y (g := g))
  let a := relativeFirst D.completion.parameter Y.parameter
  have he : e.hom ≫ j.left ≫ a.left = h ≫ D.completion.immersion.left :=
    hilbertOpenAmbientIso_fst Y D.hilbertFamily D.component D.multisection g D.completion
  have hfirst : j.left ≫ a.left ≫ D.completion.E.structureMap = (R Y D).hom :=
    (Category.assoc j.left a.left D.completion.E.structureMap).symm.trans (j ≫ a).w
  have hs : h ≫ (S Y D).hom = e.hom ≫ (R Y D).hom := by
    calc
      _ = (h ≫ D.completion.immersion.left) ≫ D.completion.E.structureMap :=
        (congrArg (fun z => h ≫ z) D.completion.immersion.w.symm).trans (Category.assoc _ _ _).symm
      _ = (e.hom ≫ j.left ≫ a.left) ≫ D.completion.E.structureMap :=
        congrArg (fun z => z ≫ D.completion.E.structureMap) he.symm
      _ = e.hom ≫ (j.left ≫ a.left ≫ D.completion.E.structureMap) := by
        simp only [Category.assoc]
      _ = _ := congrArg (fun z => e.hom ≫ z) hfirst
  have hb : e.inv ≫ h ≫ (S Y D).hom = (R Y D).hom := by
    exact (congrArg (fun z => e.inv ≫ z) hs).trans (e.inv_hom_id_assoc _)
  change v.hom ≫ ((I Y D).val.subschemeι ≫ h) ≫ (S Y D).hom = _
  simp only [Category.assoc]
  have hi : v.hom ≫ (I Y D).val.subschemeι = (J Y D).subschemeι ≫ e.inv :=
    hilbertRelativeFamilyIso_inclusion Y D.hilbertFamily D.component D.multisection g D.completion
  rw [reassoc_of% hi, hb]

/-- Every actual irreducible component of the transported universal
subscheme in the smooth relative product has dimension at most three. -/
theorem gaussianHilbertRelative_componentDimensionLE
    (degree : ClassicalProjectiveHilbertDimension) (total : ClassicalFlatFamilySupportDimension)
    (t : schemeComplexPoints (S Y D)) (C : irreducibleComponents (J Y D).subscheme) :
    SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm (componentPoint (R Y D) (J Y D) C)) (R Y D).hom ≤ 3 := by
  let i := hilbertRelativeFamilyIso Y D.hilbertFamily D.component D.multisection g D.completion
  have h := supportsDimensionLE_pullback_iso i (q Y D ≫ (S Y D).hom) 3
    (rawFamily_dimLE Y D degree total t)
  rw [relativeFamily_structure Y D] at h
  rw [show componentPoint (R Y D) (J Y D) C =
    (J Y D).subschemeι (OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles.componentGenericPoint
      (J Y D).subscheme C) from rfl, supportDimension_imagePoint]
  exact h _

variable (c : ℂ) (M : GaussianSmoothFibre Y c)
  (u : Over.mk (gaussianFiniteFamilyPoint c) ⟶ (H Y D).parameter)

private abbrev Iu := (Hilbert.Functor.pullbackFamily (X Y) u (H Y D).universal).val
private abbrev Jf := (Iu Y D c u).comap M.hilbertFibreIso.hom

/-- The native ideal of the fibre transported into the smooth compact
Gaussian model has all its irreducible component dimensions at most two. -/
theorem gaussianHilbertSheet_componentDimensionLE (degree : ClassicalProjectiveHilbertDimension)
    (C : irreducibleComponents (Jf Y D c M u).subscheme) :
    SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm (componentPoint M.F.toOver (Jf Y D c M u) C)) M.F.toOver.hom ≤ 2 := by
  let I := Iu Y D c u
  let v := M.hilbertFibreIso.hom
  let J := Jf Y D c M u
  let f := Hilbert.Functor.familyProjection (X Y) I
  let i : J.subscheme ≅ I.subscheme :=
    I.comapIso v ≪≫ asIso (pullback.snd v I.subschemeι)
  have hi : i.hom ≫ I.subschemeι = J.subschemeι ≫ v := by
    change ((I.comapIso v).hom ≫ pullback.snd v I.subschemeι) ≫ I.subschemeι = _
    rw [Category.assoc, ← pullback.condition, I.comapIso_hom_fst_assoc]
  have hf : i.hom ≫ f = J.subschemeι ≫ M.F.toOver.hom := by
    change i.hom ≫ I.subschemeι ≫ Hilbert.Functor.ambientProjection (X Y) _ = _
    rw [← Category.assoc,hi,Category.assoc,M.hilbertFibreIso_over]
    rfl
  have h : SupportsDimensionLE f D.1.natDegree :=
    hilbertFamilyBaseChange_supportDimensionLE degree (H Y D).universal
      (H Y D).universal_hilbertPolynomial (gaussianFiniteFamilyPoint c) u
  rw [gaussianHilbertPolynomial_natDegree Y D degree] at h
  have hJ := supportsDimensionLE_pullback_iso i f 2 h
  rw [hf] at hJ
  exact (supportDimension_imagePoint J.subschemeι M.F.structureMap
    (OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles.componentGenericPoint
      J.subscheme C)).trans_le (hJ _)

/-- An actual Cartesian sheet with its identified Hilbert fibre ideal
has the dimension bound in the precise grading used for its cycle. -/
theorem gaussianHilbertRelativeSheet_componentDimensionLE (degree : ClassicalProjectiveHilbertDimension)
    (v : M.F.toOver ⟶ R Y D)
    (hI : (J Y D).comap v.left = Jf Y D c M u)
    (C : irreducibleComponents ((J Y D).comap v.left).subscheme) :
    SupportDimension.supportTranscendenceDimension
      (irreducibleSetEquivPoints.symm (componentPoint M.F.toOver ((J Y D).comap v.left) C))
      M.F.toOver.hom ≤ 2 := by
  let Q (K : M.F.toOver.left.IdealSheafData) :=
    ∀ C : irreducibleComponents K.subscheme,
      SupportDimension.supportTranscendenceDimension
        (irreducibleSetEquivPoints.symm (componentPoint M.F.toOver K C)) M.F.toOver.hom ≤ 2
  have h : Q (Jf Y D c M u) := gaussianHilbertSheet_componentDimensionLE Y D c M u degree
  exact (show Q ((J Y D).comap v.left) from hI.symm ▸ h) C

#print axioms gaussianHilbertPolynomial_natDegree
#print axioms gaussianHilbertRelative_componentDimensionLE
#print axioms gaussianHilbertSheet_componentDimensionLE
#print axioms gaussianHilbertRelativeSheet_componentDimensionLE

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
