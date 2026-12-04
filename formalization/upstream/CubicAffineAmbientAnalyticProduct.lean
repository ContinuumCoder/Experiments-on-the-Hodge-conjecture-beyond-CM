import MumfordUpstream.CubicAffineAmbientProduct
import MumfordUpstream.GaussianCompactGraphProjective
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveVarietyCompactness

/-! The ordinary complex points of the actual projective bundle over
an affine base chart have the product topology. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Limits Polynomial Topology
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev CS := Over (Spec (.of ℂ))
private abbrev P := ambientProjectiveFibre
private abbrev A := ambientAffineLine
private abbrev L := compactPeriodParameterLine

private def productPoints (U V : CS) : schemeComplexPoints (U ⨯ V) ≃
    schemeComplexPoints U × schemeComplexPoints V where
  toFun x := (schemeComplexPoints.map prod.fst x, schemeComplexPoints.map prod.snd x)
  invFun y := prod.lift y.1 y.2
  left_inv x := by
    apply prod.hom_ext
    · exact prod.lift_fst _ _
    · exact prod.lift_snd _ _
  right_inv y := Prod.ext (prod.lift_fst _ _) (prod.lift_snd _ _)

private theorem continuous_productPoints (U V : CS) : Continuous (productPoints U V) :=
  (schemeComplexPoints.continuous_map prod.fst).prodMk (schemeComplexPoints.continuous_map prod.snd)

private def compactAmbientProductPoints :
    schemeComplexPoints (P ⨯ L) ≃ₜ schemeComplexPoints P × schemeComplexPoints L := by
  let E : ProjectivePresentation P.left P.hom :=
    ⟨4, 𝟙 _, inferInstance, Category.id_comp _⟩
  let F := Classical.choice parameterLine_projective
  let G := productPresentation P L E F
  let : CompactSpace (schemeComplexPoints (P ⨯ L)) := G.compactSpace_complexPoints
  let : T2Space (schemeComplexPoints P) := E.t2Space_complexPoints
  let : T2Space (schemeComplexPoints L) := F.t2Space_complexPoints
  exact Continuous.homeoOfEquivCompactToT2 (f := productPoints P L) (continuous_productPoints P L)

private def affineAmbientProductPoints :
    schemeComplexPoints (P ⨯ A) ≃ₜ schemeComplexPoints P × schemeComplexPoints A := by
  let e := compactAmbientProductPoints
  let u := finiteParameterChartOver
  let i := prod.map (𝟙 P) u
  let : IsOpenImmersion u.left := inferInstanceAs (IsOpenImmersion (OAI.PiExponent.ProjectiveLine.chartMap ℂ false))
  let : IsOpenImmersion (Over.Hom.left (𝟙 P)) := inferInstanceAs (IsOpenImmersion (𝟙 P.left))
  let : IsOpenImmersion i.left := overProdMap_isOpenImmersion (𝟙 P) u
  let C := fun z : schemeComplexPoints P × schemeComplexPoints A => (z.1, schemeComplexPoints.map u z.2)
  have hC : Continuous C :=
    continuous_fst.prodMk ((schemeComplexPoints.continuous_map u).comp continuous_snd)
  have hI : IsEmbedding (e ∘ schemeComplexPoints.map i) :=
    e.isEmbedding.comp (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i).isEmbedding
  have hEq : e ∘ schemeComplexPoints.map i = C ∘ productPoints P A := by
    funext x
    apply Prod.ext
    · change (x ≫ i) ≫ prod.fst = x ≫ prod.fst
      rw [Category.assoc, prod.map_fst, Category.comp_id]
    · change (x ≫ i) ≫ prod.snd = (x ≫ prod.snd) ≫ u
      rw [Category.assoc, prod.map_snd, Category.assoc]
  rw [hEq] at hI
  have hE := IsEmbedding.of_comp (continuous_productPoints P A) hC hI
  exact hE.toHomeomorphOfSurjective (productPoints P A).surjective

/-- The ordinary points of the affine parameter scheme are the
coordinates obtained by evaluating its universal polynomial variable. -/
def ambientAffineLinePoints : schemeComplexPoints A ≃ₜ ℂ := by
  let e : affineComplexPoints ℂ[X] ≃ ℂ := {
    toFun := fun χ => χ X
    invFun := fun t => Polynomial.aeval t
    left_inv := fun χ => by
      apply Polynomial.algHom_ext
      rw [Polynomial.aeval_X]
    right_inv := fun t => Polynomial.aeval_X t }
  have h : Continuous e.symm := by
    apply (affineComplexPoints.continuous_iff _).mpr
    intro a
    change Continuous (fun t : ℂ => Polynomial.aeval t a)
    have he (t : ℂ) : Polynomial.aeval t a = a.eval t := by
      rw [Polynomial.aeval_def]
      exact Polynomial.eval₂_id
    simpa only [he] using a.continuous
  exact (affineSchemePointHomeomorph ℂ[X]).symm.trans
    ⟨e, affineComplexPoints.continuous_eval X, h⟩

/-- The full actual affine-base ambient chart, including the points
where the first homogeneous fiber coordinate vanishes. -/
def affineBaseModelAnalyticProduct :
    schemeComplexPoints affineBaseModelOver ≃ₜ ℂ × Projectivization ℂ (Fin 5 → ℂ) :=
  (TopCat.homeoOfIso (schemeComplexPointsFunctor.mapIso affineBaseModelProductIso)).trans
    (affineAmbientProductPoints.trans
      (((ProjectiveScheme.projectiveSchemePointHomeomorph 4).symm.prodCongr ambientAffineLinePoints).trans
        (Homeomorph.prodComm _ _)))

theorem affineBaseModelAnalyticProduct_fst (x : schemeComplexPoints affineBaseModelOver) :
    (affineBaseModelAnalyticProduct x).1 =
      ambientAffineLinePoints (x ≫ affineBaseModelProductIso.hom ≫ prod.snd) := rfl

theorem affineBaseModelAnalyticProduct_snd (x : schemeComplexPoints affineBaseModelOver) :
    (affineBaseModelAnalyticProduct x).2 =
      (ProjectiveScheme.projectiveSchemePointHomeomorph 4).symm
        (x ≫ affineBaseModelProductIso.hom ≫ prod.fst) := rfl

#print axioms affineBaseModelAnalyticProduct

end

end MumfordUpstream.CubicAlgebraicAmbient
