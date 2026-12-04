import MumfordUpstream.CyclicPeriodReciprocalParameter
import Mumford.CyclicPeriodBranchCharts

/-! The compact normalization loses exactly the finitely many fibres above
the eight specified branch values and the point at infinity. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Set TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private abbrev A := affineSchemeOver ℂ ℂ[X]
private def parameterChart (i : Bool) : A ⟶ compactPeriodParameterLine :=
  Over.homMk (ProjectiveLine.chartMap ℂ i) (ProjectiveLine.chartMap_structureMap ℂ i)
private instance parameterChart_open (i : Bool) : IsOpenImmersion (parameterChart i).left :=
  ProjectiveLine.chartMap_isOpenImmersion ℂ i

private def chartPoint (i : Bool) (t : ℂ) : schemeComplexPoints compactPeriodParameterLine :=
  schemeComplexPoints.map (parameterChart i) (affineSchemePointEquiv ℂ[X] (Polynomial.aeval t))

private theorem chartPoint_cases (q : schemeComplexPoints compactPeriodParameterLine) :
    ∃ i t, chartPoint i t = q := by
  have h : schemeComplexPoints.underlying q ∈ (⨆ i : Bool, (ProjectiveLine.chartMap ℂ i).opensRange) := by
    rw [ProjectiveLine.chartMap_cover]
    trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
  have hq : q ∈ range (schemeComplexPoints.map (parameterChart i)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    exact hi
  obtain ⟨z,rfl⟩ := hq
  let ξ := (affineSchemePointEquiv ℂ[X]).symm z
  have hξ : Polynomial.aeval (ξ Polynomial.X) = ξ := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
  refine ⟨i,ξ Polynomial.X,?_⟩
  change schemeComplexPoints.map (parameterChart i)
    (affineSchemePointEquiv ℂ[X] (Polynomial.aeval (ξ Polynomial.X))) = _
  rw [hξ,Equiv.apply_symm_apply]

private abbrev affineParameterPrime (t : ℂ) :=
  affineComplexPoints.toPrimeSpectrum (A := ℂ[X]) (Polynomial.aeval t)

private theorem affineParameterPrime_mem_basicOpen (t : ℂ) (P : ℂ[X]) :
    affineParameterPrime t ∈ PrimeSpectrum.basicOpen P ↔ P.eval t ≠ 0 := by
  change P ∉ RingHom.ker (Polynomial.aeval t).toRingHom ↔ _
  rw [RingHom.mem_ker]
  have h : Polynomial.aeval t P = P.eval t := by
    rw [Polynomial.aeval_def]
    exact Polynomial.eval₂_id
  change (Polynomial.aeval t P ≠ 0) ↔ _
  rw [h]

private theorem chartPoint_underlying (i : Bool) (t : ℂ) :
    schemeComplexPoints.underlying (chartPoint i t) = ProjectiveLine.chartMap ℂ i (affineParameterPrime t) := by
  change schemeComplexPoints.underlying (schemeComplexPoints.affinePointMap
    (CommAlgCat.of ℂ ℂ[X]) (parameterChart i) (Polynomial.aeval t)) = _
  exact schemeComplexPoints.underlying_affinePointMap (CommAlgCat.of ℂ ℂ[X])
    (parameterChart i) (Polynomial.aeval t)

private def allowedParameters (b : CoverType) (p : IncidenceIndex → ℂ) :
    Set (schemeComplexPoints compactPeriodParameterLine) :=
  schemeComplexPoints.underlying ⁻¹'
    (ProjectiveLine.chartMap ℂ false '' (PrimeSpectrum.basicOpen (coverBranchPolynomial b p) : Set (PrimeSpectrum ℂ[X])))

private theorem finiteParameter_allowed (b : CoverType) (p : IncidenceIndex → ℂ) (t : ℂ) :
    finiteParameterPoint t ∈ allowedParameters b p ↔ t ∉ range p := by
  have hval : (coverBranchPolynomial b p).eval t ≠ 0 ↔ t ∉ range p := by
    refine ⟨?_, unbranched_coverEvaluation_ne_zero b p t⟩
    rintro h ⟨i,rfl⟩
    apply h
    rw [coverBranchPolynomial_at_branch b p i,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,
      zero_pow (show branchExponent b i ≠ 0 by cases b <;> cases i <;>
        simp [branchExponent,CoverType.firstExponent]),zero_mul]
  exact (show chartPoint false t ∈ allowedParameters b p ↔ _ from by
    change schemeComplexPoints.underlying (chartPoint false t) ∈ ProjectiveLine.chartMap ℂ false ''
      (PrimeSpectrum.basicOpen (coverBranchPolynomial b p) : Set (PrimeSpectrum ℂ[X])) ↔ _
    rw [chartPoint_underlying]
    have hi : Function.Injective (ProjectiveLine.chartMap ℂ false) :=
      (ProjectiveLine.chartMap ℂ false).isOpenEmbedding.injective
    rw [hi.mem_set_image]
    exact (affineParameterPrime_mem_basicOpen t (coverBranchPolynomial b p)).trans hval)

private theorem parameterInfinity_not_allowed (b : CoverType) (p : IncidenceIndex → ℂ) :
    reciprocalParameterPoint 0 ∉ allowedParameters b p := by
  intro h
  change schemeComplexPoints.underlying (chartPoint true 0) ∈ ProjectiveLine.chartMap ℂ false ''
    (PrimeSpectrum.basicOpen (coverBranchPolynomial b p) : Set (PrimeSpectrum ℂ[X])) at h
  rw [chartPoint_underlying] at h
  have hm : ProjectiveLine.chartMap ℂ true (affineParameterPrime 0) ∈ (ProjectiveLine.chartMap ℂ false).opensRange := by
    obtain ⟨z,_,hz⟩ := h
    exact ⟨z,hz⟩
  change affineParameterPrime 0 ∈ (ProjectiveLine.chartMap ℂ true) ⁻¹ᵁ (ProjectiveLine.chartMap ℂ false).opensRange at hm
  have hpre : (ProjectiveLine.chartMap ℂ true) ⁻¹ᵁ (ProjectiveLine.chartMap ℂ false).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : ℂ[X]) := ProjectiveLine.chartMap_preimage_other ℂ true
  rw [hpre] at hm
  exact ((affineParameterPrime_mem_basicOpen 0 Polynomial.X).mp hm) (by simp)

private theorem allowedParameters_complement (b : CoverType) (p : IncidenceIndex → ℂ) :
    (allowedParameters b p)ᶜ = {reciprocalParameterPoint 0} ∪ ⋃ i, {finiteParameterPoint (p i)} := by
  ext q
  refine ⟨?_,?_⟩
  · intro hq
    obtain ⟨i,t,rfl⟩ := chartPoint_cases q
    cases i
    · change finiteParameterPoint t ∉ allowedParameters b p at hq
      have ht : t ∈ range p := not_not.mp (fun h => hq ((finiteParameter_allowed b p t).mpr h))
      obtain ⟨i,rfl⟩ := ht
      exact Or.inr (mem_iUnion.mpr ⟨i,rfl⟩)
    · change reciprocalParameterPoint t ∉ allowedParameters b p at hq
      change reciprocalParameterPoint t ∈ {reciprocalParameterPoint 0} ∪ ⋃ i, {finiteParameterPoint (p i)}
      by_cases ht : t = 0
      · subst t
        exact Or.inl rfl
      · rw [← finiteParameterPoint_inv_eq_reciprocal t ht] at hq ⊢
        have he : t⁻¹ ∈ range p := not_not.mp (fun h => hq ((finiteParameter_allowed b p _).mpr h))
        obtain ⟨i,hi⟩ := he
        exact Or.inr (mem_iUnion.mpr ⟨i,congrArg finiteParameterPoint hi.symm⟩)
  · rintro (h | h)
    · obtain rfl : q = reciprocalParameterPoint 0 := h
      exact parameterInfinity_not_allowed b p
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain rfl : q = finiteParameterPoint (p i) := hi
      exact fun hm => (finiteParameter_allowed b p (p i)).mp hm ⟨i,rfl⟩

/-- The complement of the actual unbranched open is the stated union of fibres
of the original finite projective projection on complex points. -/
theorem compactPeriodUnbranchedPointSet_complement_eq_fibres
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    (compactPeriodUnbranchedPointSet b p hp)ᶜ =
      (schemeComplexPoints.map (compactPeriodProjectionOver b p hp) ⁻¹' {reciprocalParameterPoint 0}) ∪
      ⋃ i, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) ⁻¹' {finiteParameterPoint (p i)} := by
  change (schemeComplexPoints.map (compactPeriodProjectionOver b p hp) ⁻¹' allowedParameters b p)ᶜ = _
  rw [← preimage_compl,allowedParameters_complement,preimage_union,preimage_iUnion]

theorem compactPeriodUnbranchedPointSet_complement_finite
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    (compactPeriodUnbranchedPointSet b p hp)ᶜ.Finite := by
  rw [compactPeriodUnbranchedPointSet_complement_eq_fibres]
  exact (compactPeriodProjection_complexPoints_finite b p hp _).union
    (finite_iUnion fun i => compactPeriodProjection_complexPoints_finite b p hp (finiteParameterPoint (p i)))

/-- The specified path inclusion omits this finite set of actual compact points. -/
theorem compactPeriodPathInclusion_range_complement_finite
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    (range (compactPeriodPathInclusion b p hp))ᶜ.Finite := by
  have he : range (compactPeriodPathInclusion b p hp) = compactPeriodUnbranchedPointSet b p hp := by
    ext z
    refine ⟨?_,?_⟩
    · rintro ⟨y,rfl⟩
      exact (compactPeriodOpenCoordinateHomeomorph b p hp y).property
    · intro hz
      obtain ⟨y,hy⟩ := (compactPeriodOpenCoordinateHomeomorph b p hp).surjective ⟨z,hz⟩
      exact ⟨y,congrArg Subtype.val hy⟩
  rw [he]
  exact compactPeriodUnbranchedPointSet_complement_finite b p hp

#print axioms compactPeriodUnbranchedPointSet_complement_eq_fibres
#print axioms compactPeriodPathInclusion_range_complement_finite

end

end MumfordUpstream.CyclicPeriodCompactCurve
