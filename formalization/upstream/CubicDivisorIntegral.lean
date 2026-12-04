import MumfordUpstream.CubicDivisorChartPoints
import MumfordUpstream.CubicAmbientIntegral

/-! Integrality of the compact cubic follows from the homogeneous quotient
rings of its two affine-base charts. The punctured-base intersection contains
the point with last homogeneous coordinate one over parameter one. -/

namespace MumfordUpstream.CubicAlgebraicDivisorGlobal

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicDivisorCharts
open CubicAlgebraicDivisorOverlap CubicProjectiveBaseTransition CubicAlgebraicBaseProjection
open CubicCompactPivotChart Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev pt (A : CubicCoefficients ℂ) (k : ℂ) := cubicChartZPoint A true k
private abbrev x (A : CubicCoefficients ℂ) (k : ℂ) :=
  (pt A k ≫ chartDivisorInclusion A true) (IsLocalRing.closedPoint ℂ)

theorem cubicChartZPoint_mem_overlap (A : CubicCoefficients ℂ) (k : ℂ) :
    x A k ∈ overlapToInfinity.opensRange ↔ k ≠ 0 := by
  rw [infinityOverlap_range]
  change (pt A k ≫ chartDivisorInclusion A true ≫ projectiveStructure chartBase)
    (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.basicOpen (Polynomial.X : chartBase) ↔ _
  rw [cubicChartZPoint_over]
  change Polynomial.eval k Polynomial.X ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  rw [Polynomial.eval_X, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

private theorem divisorOverlap_nonempty (A : CubicCoefficients ℂ) :
    Nonempty (chartDivisorOverlapScheme A false) := by
  let d := pt A 1
  let f := d ≫ chartDivisorInclusion A true
  have hRange : Set.range f ⊆ Set.range overlapToInfinity := by
    rintro _ ⟨s,rfl⟩
    rw [Subsingleton.elim s (IsLocalRing.closedPoint ℂ)]
    exact (cubicChartZPoint_mem_overlap A 1).mpr one_ne_zero
  let g := IsOpenImmersion.lift overlapToInfinity f hRange
  have hg : g ≫ overlapToInfinity = f := IsOpenImmersion.lift_fac _ _ _
  let w := pullback.lift d g hg.symm
  exact ⟨(w ≫ (chartDivisorOverlapIso A).inv) (IsLocalRing.closedPoint ℂ)⟩

private theorem chartDivisorScheme_isIntegral (A : CubicCoefficients ℂ) (b : Bool)
    (hB : IsDomain (MvPolynomial (Fin 5) chartBase ⧸
      Ideal.span {(cubicChartForm A b : MvPolynomial (Fin 5) chartBase)})) :
    IsIntegral (chartDivisorScheme A b) := by
  let F := cubicIdeal (cubicChartForm A b)
  let g := GradedQuotient.HomogeneousIdeal.quotientGrading F
  change IsIntegral (Proj g)
  let : IsDomain (MvPolynomial (Fin 5) chartBase ⧸ F.toIdeal) := hB
  apply OAI.NumericalDimensionOneCurveAux.proj_integral
  intro he
  let z : Proj g := (cubicChartZPoint A b 0) (IsLocalRing.closedPoint ℂ)
  exact z.not_irrelevant_le (he ▸ bot_le)

theorem cubicDivisorScheme_isIntegral_of_chartQuotients (A : CubicCoefficients ℂ)
    (hB : ∀ b : Bool, IsDomain (MvPolynomial (Fin 5) chartBase ⧸
      Ideal.span {(cubicChartForm A b : MvPolynomial (Fin 5) chartBase)})) :
    IsIntegral (cubicDivisorScheme A) := by
  let : ∀ b : Bool, IsIntegral (chartDivisorScheme A b) := fun b => chartDivisorScheme_isIntegral A b (hB b)
  let : Nonempty (chartDivisorOverlapScheme A false) := divisorOverlap_nonempty A
  let : IsIntegral (chartDivisorOverlapScheme A false) :=
    isIntegral_of_isOpenImmersion (chartDivisorOverlapToChart A false)
  have hIntegral (b : Bool) : IsIntegral (chartDivisorScheme A b) := chartDivisorScheme_isIntegral A b (hB b)
  have hDense : DenseRange (divisorOverlapImmersion A) := by
    intro v
    obtain ⟨b,y,rfl⟩ := divisorCharts_cover A v
    let : IrreducibleSpace (chartDivisorScheme A b) := (isIntegral_iff_irreducibleSpace_and_isReduced _).mp (hIntegral b) |>.1
    let : IsOpenImmersion (divisorOverlapToChart A b) := by
      cases b
      · exact chartDivisorOverlapToChart_open A false
      · change IsOpenImmersion ((chartDivisorOverlapIso A).hom ≫ chartDivisorOverlapToChart A true)
        infer_instance
    have hd : DenseRange (divisorOverlapToChart A b) :=
      (divisorOverlapToChart A b).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
    have h := mem_closure_image (divisorChartImmersion A b).continuous.continuousAt (hd y)
    rw [← Set.range_comp] at h
    change divisorChartImmersion A b y ∈ closure (Set.range (divisorOverlapToChart A b ≫ divisorChartImmersion A b)) at h
    rwa [divisorOverlap_comm] at h
  have h := (IrreducibleSpace.isIrreducible_univ (chartDivisorOverlapScheme A false)).image
    (divisorOverlapImmersion A) (divisorOverlapImmersion A).continuous.continuousOn
  rw [Set.image_univ] at h
  have hi := h.closure
  rw [hDense.closure_eq] at hi
  let : IrreducibleSpace (cubicDivisorScheme A) := (irreducibleSpace_def _).mpr hi
  let cover : (cubicDivisorScheme A).OpenCover := Scheme.Cover.mkOfCovers Bool (chartDivisorScheme A)
    (divisorChartImmersion A) (fun s => by
      obtain ⟨b,y,hy⟩ := divisorCharts_cover A s
      exact ⟨b,y,hy⟩) (fun _ => inferInstance)
  let : ∀ b : cover.I₀, IsReduced (cover.X b) := fun b =>
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mp (hIntegral b) |>.2
  let : IsReduced (cubicDivisorScheme A) := IsReduced.of_openCover _ cover
  exact isIntegral_of_irreducibleSpace_of_isReduced _

#print axioms cubicChartZPoint_mem_overlap
#print axioms cubicDivisorScheme_isIntegral_of_chartQuotients

end
end MumfordUpstream.CubicAlgebraicDivisorGlobal
