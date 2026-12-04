import MumfordUpstream.GaussianWeierstrassIntegralTarget
import MumfordUpstream.GaussianCompactGraphProjective

/-! The projective closure of the actual Gaussian Weierstrass chart over
its original parameter line. -/

namespace MumfordUpstream.GaussianWeierstrassProjective

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open Mumford.Cubic MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassScheme
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped MonoidalCategory

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Presentation (X : CS) := Foundations.Scheme.SmoothProjective.ProjectivePresentation X.left X.hom
private abbrev P := Over.mk (Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase 6)
private abbrev L := compactPeriodParameterLine
private abbrev N := Albanese.Construction.ProjectiveCover.polynomialChartOver 6 (Fin.last 6)
private abbrev R := Foundations.Scheme.ProjectiveChartToPolynomial.projectiveChartPolynomial 6 (Fin.last 6)
private abbrev W (p : IncidenceIndex → ℂ) := affineSchemeOver ℂ (WeierstrassOpenRing p)

variable (p : IncidenceIndex → ℂ)

private def affineCoordinate (i : Fin 6) : WeierstrassRing p :=
  Fin.lastCases (AdjoinRoot.root (weierstrassEquation p))
    (fun j => AdjoinRoot.of (weierstrassEquation p) (MvPolynomial.X j)) i

private def chartAlgebra : R →ₐ[ℂ] WeierstrassRing p :=
  MvPolynomial.aeval (affineCoordinate p ∘ (finSuccAboveEquiv (Fin.last 6)).symm)

private theorem chartAlgebra_coordinate (i : Fin 6) :
    chartAlgebra p (MvPolynomial.X (finSuccAboveEquiv (Fin.last 6) i)) = affineCoordinate p i := by
  simp only [chartAlgebra, MvPolynomial.aeval_X, Function.comp_apply, Equiv.symm_apply_apply]

private theorem chartAlgebra_surjective : Function.Surjective (chartAlgebra p) := by
  let f := chartAlgebra p
  let A := f.range
  let q := weierstrassEquation p
  have hy : AdjoinRoot.root q ∈ A := by
    refine ⟨MvPolynomial.X (finSuccAboveEquiv (Fin.last 6) (Fin.last 5)), ?_⟩
    change chartAlgebra p _ = _
    rw [chartAlgebra_coordinate, affineCoordinate, Fin.lastCases_last]
  have hx (i : Fin 5) : AdjoinRoot.of q (MvPolynomial.X i) ∈ A := by
    refine ⟨MvPolynomial.X (finSuccAboveEquiv (Fin.last 6) i.castSucc), ?_⟩
    change chartAlgebra p _ = _
    rw [chartAlgebra_coordinate, affineCoordinate, Fin.lastCases_castSucc]
  have hb (g : WeierstrassBase) : AdjoinRoot.of q g ∈ A := by
    induction g using MvPolynomial.induction_on with
    | C z => exact A.algebraMap_mem z
    | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
    | mul_X a i ha => rw [map_mul]; exact A.mul_mem ha (hx i)
  intro z
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  change AdjoinRoot.mk q g ∈ A
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact A.mul_mem (hb a) (A.pow_mem hy _)

private def affineToChart : W p ⟶ N :=
  affineAlgHomOverSpecEquiv ℂ _ _
    ((Algebra.algHom ℂ (WeierstrassRing p) (WeierstrassOpenRing p)).comp (chartAlgebra p))

private theorem affineToChart_isImmersion : IsImmersion (affineToChart p).left := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap (WeierstrassRing p) (WeierstrassOpenRing p)))
  let f := Spec.map (CommRingCat.ofHom (chartAlgebra p).toRingHom)
  let : IsOpenImmersion g := IsOpenImmersion.of_isLocalization (weierstrassDenominator p)
  let : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ (chartAlgebra_surjective p)
  change IsImmersion (Spec.map (CommRingCat.ofHom
    (((Algebra.algHom ℂ (WeierstrassRing p) (WeierstrassOpenRing p)).comp
      (chartAlgebra p)).toRingHom)))
  have h : Spec.map (CommRingCat.ofHom
      (((Algebra.algHom ℂ (WeierstrassRing p) (WeierstrassOpenRing p)).comp
        (chartAlgebra p)).toRingHom)) = g ≫ f := by
    rw [← Spec.map_comp]
    rfl
  rw [h]
  infer_instance

/-- The affine Weierstrass chart uses the six coordinates consisting of
the cubic coefficients, the auxiliary base coordinate, and `x,y`. -/
def weierstrassToProjectiveSpace : W p ⟶ P :=
  affineToChart p ≫ Albanese.Construction.ProjectiveCover.polynomialChartOverMap 6 (Fin.last 6)

theorem weierstrassToProjectiveSpace_isImmersion : IsImmersion (weierstrassToProjectiveSpace p).left := by
  let : IsImmersion (affineToChart p).left := affineToChart_isImmersion p
  let : IsOpenImmersion
      (Albanese.Construction.ProjectiveCover.polynomialChartOverMap 6 (Fin.last 6)).left :=
    inferInstanceAs (IsOpenImmersion
      (Foundations.Scheme.ProjectiveChart.projectiveAffineChartMap 6 (Fin.last 6)))
  change IsImmersion ((affineToChart p).left ≫
    (Albanese.Construction.ProjectiveCover.polynomialChartOverMap 6 (Fin.last 6)).left)
  infer_instance

private abbrev M := pullback P.hom L.hom

private def affineGraph : (W p).left ⟶ M :=
  pullback.lift (weierstrassToProjectiveSpace p).left (gaussianWeierstrassParameter p).left
    ((weierstrassToProjectiveSpace p).w.trans (gaussianWeierstrassParameter p).w.symm)

private theorem affineGraph_isImmersion : IsImmersion (affineGraph p) := by
  let c := gaussianWeierstrassParameter p
  let j := weierstrassToProjectiveSpace p
  let : IsSeparated L.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  let e := pullback.congrHom c.w (rfl : L.hom = L.hom)
  let g := pullback.lift (𝟙 (W p).left) c.left (Category.id_comp (c.left ≫ L.hom))
  let h := pullback.map (W p).hom L.hom P.hom L.hom j.left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans j.w.symm) (by simp)
  have hf : affineGraph p = g ≫ e.hom ≫ h := by
    apply pullback.hom_ext <;> simp [affineGraph, c, j, e, g, h, pullback.map]
  let : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion
    (pullback.lift (𝟙 (W p).left) c.left (Category.id_comp (c.left ≫ L.hom))))
  let : IsImmersion h := MorphismProperty.pullbackMap (P := @IsImmersion)
    (weierstrassToProjectiveSpace_isImmersion p) (inferInstance : IsImmersion (𝟙 L.left))
    j.w.symm (Category.id_comp L.hom).symm
  rw [hf]
  infer_instance

private theorem ambient_isProper : IsProper (pullback.fst P.hom L.hom ≫ P.hom) := by
  let : IsProper L.hom := ProjectiveLine.structureMap_isProper ℂ
  let : IsProper P.hom := inferInstanceAs
    (IsProper (Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase 6))
  infer_instance

private instance affineGraph_quasiCompact : QuasiCompact (affineGraph p) := by
  have h := ambient_isProper
  have : M.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (pullback.fst P.hom L.hom ≫ P.hom)]
    infer_instance
  let : CompactSpace (W p).left := inferInstanceAs (CompactSpace (Spec (.of (WeierstrassOpenRing p))))
  infer_instance

/-- The scheme-theoretic closure of the branch-free Gaussian Weierstrass
model with its original parameter morphism. -/
def gaussianWeierstrassProjective : CS :=
  Over.mk ((affineGraph p).imageι ≫ pullback.fst P.hom L.hom ≫ P.hom)

def gaussianWeierstrassProjectiveParameter : gaussianWeierstrassProjective p ⟶ L :=
  Over.homMk ((affineGraph p).imageι ≫ pullback.snd P.hom L.hom) (by
    rw [Category.assoc, ← pullback.condition]
    rfl)

def gaussianWeierstrassProjectiveOpen : W p ⟶ gaussianWeierstrassProjective p :=
  Over.homMk (affineGraph p).toImage (by
    change (affineGraph p).toImage ≫ (affineGraph p).imageι ≫ pullback.fst P.hom L.hom ≫ P.hom = _
    rw [← Category.assoc, ← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc]
    rw [affineGraph, pullback.lift_fst_assoc, (weierstrassToProjectiveSpace p).w])

theorem gaussianWeierstrassProjectiveOpen_isOpenImmersion :
    IsOpenImmersion (gaussianWeierstrassProjectiveOpen p).left := by
  let : IsImmersion (affineGraph p) := affineGraph_isImmersion p
  change IsOpenImmersion (affineGraph p).toImage
  infer_instance

theorem gaussianWeierstrassProjectiveOpen_isDominant :
    IsDominant (gaussianWeierstrassProjectiveOpen p).left := by
  change IsDominant (affineGraph p).toImage
  infer_instance

theorem gaussianWeierstrassProjectiveOpen_parameter :
    gaussianWeierstrassProjectiveOpen p ≫ gaussianWeierstrassProjectiveParameter p =
      gaussianWeierstrassParameter p := by
  apply Over.OverMorphism.ext
  change (affineGraph p).toImage ≫ (affineGraph p).imageι ≫ pullback.snd P.hom L.hom = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, affineGraph, pullback.lift_snd]

theorem gaussianWeierstrassProjective_isProper : IsProper (gaussianWeierstrassProjective p).hom := by
  let : IsProper (pullback.fst P.hom L.hom ≫ P.hom) := ambient_isProper
  change IsProper ((affineGraph p).imageι ≫ pullback.fst P.hom L.hom ≫ P.hom)
  infer_instance

instance gaussianWeierstrassProjective_isIntegral : IsIntegral (gaussianWeierstrassProjective p).left := by
  let : IsIntegral (W p).left := inferInstanceAs (IsIntegral (Spec (.of (WeierstrassOpenRing p))))
  exact Resolution.Blowups.Integral.SchemeImage.Construction.scheme_image_isIntegral (affineGraph p)

private def spacePresentation : Presentation P where
  ambientDimension := 6
  embedding := 𝟙 _
  closedImmersion := inferInstance
  over_base := Category.id_comp _

private theorem linePresentation : Nonempty (Presentation L) := by
  let : IsProper L.hom := ProjectiveLine.structureMap_isProper ℂ
  let : Nonempty L.left := ⟨(ProjectiveLine.chartMap ℂ false) ⟨⊥, Ideal.isPrime_bot⟩⟩
  obtain ⟨n, j, hj, hBase⟩ := NumericalAmpleness.ample_finite_projective_embedding L.hom
    (ProjectiveO1.lineBundle (R := ℂ) (σ := Bool)) ProjectiveO1.lineBundle_ample
  exact ⟨⟨n, j, hj, hBase⟩⟩

theorem gaussianWeierstrassProjective_projective : Nonempty (Presentation (gaussianWeierstrassProjective p)) := by
  obtain ⟨Q⟩ := linePresentation
  let T := Albanese.Construction.SegreClosed.tensorProjectivePresentation P L spacePresentation Q
  let j := (affineGraph p).imageι
  refine ⟨⟨T.ambientDimension, j ≫ T.embedding, ?_, ?_⟩⟩
  · let : IsClosedImmersion T.embedding := T.closedImmersion
    infer_instance
  · rw [Category.assoc, T.over_base]
    rfl

#print axioms gaussianWeierstrassProjective_projective
#print axioms gaussianWeierstrassProjectiveOpen_isOpenImmersion
#print axioms gaussianWeierstrassProjectiveOpen_parameter

end

end MumfordUpstream.GaussianWeierstrassProjective
