import MumfordUpstream.CurveFibreCodimension
import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineProper
import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineCharts
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
import OAI.AlgebraicGeometry.Betti.ProjectiveCohomology
import OAI.AlgebraicGeometry.DivisorClass.Chern.SupportCodimension
import OAI.AlgebraicGeometry.Divisors.LineBundles.Integral.ClosedImage
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Closed.PointClosureDimension

/-! The dimension formula for the actual integral fibres over the
projective parameter line, including the point at infinity. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.PiExponent
open scoped Polynomial

noncomputable section

private abbrev B : Over ProjectiveSpace.complexBase := Over.mk (ProjectiveLine.structureMap ℂ)

private def parameterChart (i : Bool) : affineSchemeOver ℂ ℂ[X] ⟶ B :=
  Over.homMk (ProjectiveLine.chartMap ℂ i) (ProjectiveLine.chartMap_structureMap ℂ i)

private instance parameterChart_open (i : Bool) : IsOpenImmersion (parameterChart i).left :=
  ProjectiveLine.chartMap_isOpenImmersion ℂ i

/-- The two affine charts give the literal evaluation factorization
of each complex point of the projective line. -/
theorem projectiveLine_point_factors_polynomialChart (s : schemeComplexPoints B) :
    ∃ (i : Bool) (c : ℂ), s.left = polynomialEvalPoint c ≫ ProjectiveLine.chartMap ℂ i := by
  have h : schemeComplexPoints.underlying s ∈
      (⨆ i : Bool, (ProjectiveLine.chartMap ℂ i).opensRange) := by
    rw [ProjectiveLine.chartMap_cover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  have hs : s ∈ Set.range (schemeComplexPoints.map (parameterChart i)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    exact hi
  obtain ⟨z, rfl⟩ := hs
  let ξ := (affineSchemePointEquiv ℂ[X]).symm z
  let c := ξ Polynomial.X
  have hξ : Polynomial.aeval c = ξ := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
  have hz : affineSchemePointEquiv ℂ[X] (Polynomial.aeval c) = z := by
    rw [hξ, Equiv.apply_symm_apply]
  refine ⟨i, c, ?_⟩
  change z.left ≫ ProjectiveLine.chartMap ℂ i = _
  rw [← hz, affineComplexPointsOverEquiv_left]
  rfl

private theorem genericPointSupport_dimension {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ ProjectiveSpace.complexBase) :
    SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm (genericPoint X)) f =
      TranscendenceDimension.schemeTranscendenceDimension f := by
  have hp : CycleClass.Geometric.StratumClosure.integralImageClosure (𝟙 X) =
      irreducibleSetEquivPoints.symm (genericPoint X) := by
    apply irreducibleSetEquivPoints.injective
    rw [Divisors.LineBundles.Integral.ClosedImage.BundleCycles.integralClosedImage_genericPoint,
      irreducibleSetEquivPoints.apply_symm_apply]
    rfl
  have h := CycleClass.Geometric.StratumClosure.schemeTranscendenceDimension_eq_imageClosure (𝟙 X) f
  rw [Category.id_comp, hp] at h
  exact h.symm

private abbrev Variety := IntegralProjective.IntegralProjectiveVariety

/-- The dimension formula for a smooth integral model of the actual
scheme-theoretic fibre of a dominant projective-line morphism. -/
theorem dimensionOfDominantSmoothProjectiveCurveFibre
    (X : Variety) (f : X.toOver ⟶ B) (hDom : IsDominant f.left)
    (s : schemeComplexPoints B) (F : Variety)
    (E : F.toOver ≅ Over.mk (pullback.snd f.left s.left)) :
    F.complexDimension + 1 = X.complexDimension := by
  let : IsDominant f.left := hDom
  let : IsIntegral X.toOver.left := inferInstanceAs (IsIntegral X.carrier)
  let : LocallyOfFiniteType X.structureMap := inferInstanceAs (LocallyOfFiniteType X.structureMap)
  let : IsLocallyNoetherian X.carrier := LocallyOfFiniteType.isLocallyNoetherian X.structureMap
  let : IsLocallyNoetherian X.toOver.left := ‹IsLocallyNoetherian X.carrier›
  let : IsSeparated B.hom := inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ))
  have hSec : IsClosedImmersion (s.left ≫ B.hom) := by
    rw [s.w]
    exact inferInstanceAs (IsClosedImmersion (𝟙 ProjectiveSpace.complexBase))
  let : IsClosedImmersion s.left := IsClosedImmersion.of_comp s.left B.hom
  let Z := pullback f.left s.left
  let e : F.carrier ≅ Z := (Over.forget _).mapIso E
  let : IsIntegral Z := IsIntegral.of_isIso e.hom
  let π : Z ⟶ X.carrier := pullback.fst f.left s.left
  let i : F.carrier ⟶ X.carrier := e.hom ≫ π
  let : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (e.hom ≫ pullback.fst f.left s.left))
  have hOne : Order.coheight (π (genericPoint Z)) = 1 := by
    obtain ⟨j, c, hs⟩ := projectiveLine_point_factors_polynomialChart s
    let m := ProjectiveLine.chartMap ℂ j
    let : IsOpenImmersion m := ProjectiveLine.chartMap_isOpenImmersion ℂ j
    have h (t : Spec (.of ℂ) ⟶ B.left) [IsIntegral (pullback f.left t)]
        (ht : t = polynomialEvalPoint c ≫ m) :
        Order.coheight ((pullback.fst (C := Scheme) f.left t)
          (genericPoint (pullback (C := Scheme) f.left t))) = 1 := by
      subst t
      exact coheight_generic_of_integral_fibre_on_polynomial_chart f.left m c
    exact h s.left hs
  have he : e.hom (genericPoint F.carrier) = genericPoint Z := genericPoint_eq_of_isOpenImmersion e.hom
  have hi : Order.coheight (i (genericPoint F.carrier)) = 1 := by
    change Order.coheight (π (e.hom (genericPoint F.carrier))) = 1
    rwa [he]
  have hX := DivisorClass.Chern.SupportCodimension.Construction.pointClosure_dimension_add_one
    X.structureMap (i (genericPoint F.carrier)) hi
  have hMap : i ≫ X.structureMap = F.structureMap := by
    change (E.hom.left ≫ pullback.fst f.left s.left) ≫ X.toOver.hom = F.toOver.hom
    have hs := s.w
    change s.left ≫ B.hom = 𝟙 _ at hs
    calc
      (E.hom.left ≫ pullback.fst f.left s.left) ≫ X.toOver.hom =
          E.hom.left ≫ (pullback.fst f.left s.left ≫ f.left) ≫ B.hom := by
        rw [← f.w]
        simp only [Category.assoc]
      _ = E.hom.left ≫ pullback.snd f.left s.left := by
        rw [pullback.condition]
        simp only [Category.assoc, hs, Category.comp_id]
      _ = F.toOver.hom := E.hom.w
  have hF := IntersectionTheory.ProjectionFormula.Closed.PointClosureDimension.dimension
    i X.structureMap (genericPoint F.carrier)
  rw [hMap, genericPointSupport_dimension] at hF
  rw [X.complexDimension_eq_transcendenceDimension, F.complexDimension_eq_transcendenceDimension]
  rw [hF]
  exact hX

#print axioms projectiveLine_point_factors_polynomialChart
#print axioms dimensionOfDominantSmoothProjectiveCurveFibre

end

end MumfordUpstream.PrincipalCurveFibre
