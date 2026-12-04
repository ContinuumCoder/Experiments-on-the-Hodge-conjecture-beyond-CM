import MumfordUpstream.CyclicEisensteinAffineDeck
import MumfordUpstream.CyclicPeriodBranchStabilizer

/-! At a double branch value the normalized Eisenstein fibre has local
stabilizer exactly the cube roots of unity. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicEisensteinAffineNormalization OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev A := EisensteinAffineRing p

private def eisensteinAffineOver : affineSchemeOver ℂ (A p) ⟶ compactPeriodOver .eisenstein p hp :=
  Over.homMk (compactEisensteinAffineOpen p hp) (compactEisensteinAffineOpen_over_base p hp)

private instance : IsOpenImmersion (eisensteinAffineOver p hp).left :=
  compactEisensteinAffineOpen_isOpenImmersion p hp

private def chartPoint (χ : affineComplexPoints (A p)) : schemeComplexPoints (compactPeriodOver .eisenstein p hp) :=
  affineSchemePointEquiv (A p) χ ≫ eisensteinAffineOver p hp

private theorem chartPoint_injective : Function.Injective (chartPoint p hp) :=
  (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (eisensteinAffineOver p hp)).injective.comp
    (affineSchemePointEquiv (A p)).injective

private theorem exists_chartPoint (x : schemeComplexPoints (compactPeriodOver .eisenstein p hp))
    (t : ℂ) (hx : schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) x = finiteParameterPoint t) :
    ∃ χ : affineComplexPoints (A p), chartPoint p hp χ = x := by
  let q := affineSchemePointEquiv ℂ[X] (Polynomial.aeval t)
  have hChart : schemeComplexPoints.underlying (finiteParameterPoint t) ∈
      Set.range (ProjectiveLine.chartMap ℂ false) := ⟨schemeComplexPoints.underlying q, rfl⟩
  let : IsOpenImmersion (compactEisensteinAffineOpen p hp) := compactEisensteinAffineOpen_isOpenImmersion p hp
  have hMem : schemeComplexPoints.underlying x ∈ (compactEisensteinAffineOpen p hp).opensRange := by
    change schemeComplexPoints.underlying x ∈ Set.range (compactEisensteinAffineOpen p hp)
    rw [compactEisensteinAffineOpen_range]
    change schemeComplexPoints.underlying (schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) x) ∈
      Set.range (ProjectiveLine.chartMap ℂ false)
    rwa [hx]
  have hRange : x ∈ Set.range (schemeComplexPoints.map (eisensteinAffineOver p hp)) := by
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    exact hMem
  obtain ⟨q, hq⟩ := hRange
  refine ⟨(affineSchemePointEquiv (A p)).symm q, ?_⟩
  change q ≫ eisensteinAffineOver p hp = x at hq
  simpa only [chartPoint, Equiv.apply_symm_apply] using hq

private theorem chartPoint_projection (χ : affineComplexPoints (A p)) :
    schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) (chartPoint p hp χ) =
      finiteParameterPoint (χ (algebraMap ℂ[X] (A p) X)) := by
  let f := Algebra.algHom ℂ ℂ[X] (A p)
  let g := affineAlgHomOverSpecEquiv ℂ ℂ[X] (A p) f
  have hπ : eisensteinAffineOver p hp ≫ compactPeriodProjectionOver .eisenstein p hp = g ≫ finiteParameterChartOver := by
    apply Over.OverMorphism.ext
    exact compactEisensteinAffineOpen_over_projection p hp
  have hf : affineComplexPoints.comap f χ = Polynomial.aeval (χ (algebraMap ℂ[X] (A p) X)) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    rfl
  change (affineSchemePointEquiv (A p) χ ≫ eisensteinAffineOver p hp) ≫ _ = _
  rw [Category.assoc, hπ, ← Category.assoc, ← affineSchemePointEquiv_comap, hf]
  rfl

private theorem chartPoint_w_sq (χ : affineComplexPoints (A p)) :
    χ (chartW p) ^ 2 = (lastBranchPolynomial p).eval (χ (algebraMap ℂ[X] (A p) X)) := by
  have hW : chartW p ^ 2 = algebraMap ℂ[X] (A p) (lastBranchPolynomial p) := by
    have h : AdjoinRoot.mk (secondaryPolynomial p) (secondaryPolynomial p) = 0 := AdjoinRoot.mk_self
    rw [secondaryPolynomial, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    change AdjoinRoot.root (secondaryPolynomial p) ^ 2 =
      algebraMap ℂ[X] (SecondaryRing p) (lastBranchPolynomial p) at h
    unfold chartW
    rw [← map_pow, h, ← IsScalarTower.algebraMap_apply]
  have h := congrArg χ hW
  rw [map_pow] at h
  let f := Algebra.algHom ℂ ℂ[X] (A p)
  have he : χ.comp f = Polynomial.aeval (χ (algebraMap ℂ[X] (A p) X)) := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    rfl
  calc
    _ = (χ.comp f) (lastBranchPolynomial p) := h
    _ = Polynomial.aeval _ (lastBranchPolynomial p) :=
      congrArg (fun g : ℂ[X] →ₐ[ℂ] ℂ => g (lastBranchPolynomial p)) he
    _ = _ := by rw [Polynomial.aeval_def]; exact Polynomial.eval₂_id

include hp in
private theorem doubleBranch_Q_ne_zero (i : Fin 4) :
    (lastBranchPolynomial p).eval (p (.inl i)) ≠ 0 := by
  simp only [lastBranchPolynomial, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun h => nomatch hp h

private theorem chartPoint_deck [Fact (Irreducible (coverPolynomial .eisenstein p))]
    (ζ : ℂ) (hζ : ζ ^ CoverType.eisenstein.coverDegree = 1) (χ : affineComplexPoints (A p)) :
    compactPeriodDeckPointMap .eisenstein p hp ζ hζ (chartPoint p hp χ) =
      chartPoint p hp (χ.comp ((eisensteinAffineDeck p hp ζ hζ).toAlgHom.restrictScalars ℂ)) := by
  let D := (compactPeriodDeckOver .eisenstein p hp ζ hζ).hom
  let g := (eisensteinAffineDeck p hp ζ hζ).toAlgHom.restrictScalars ℂ
  let d := affineAlgHomOverSpecEquiv ℂ (A p) (A p) g
  let j := eisensteinAffineOver p hp
  have h : j ≫ D = d ≫ j := by
    apply Over.OverMorphism.ext
    exact compactPeriodDeck_restricts_eisensteinAffine p hp ζ hζ
  change (affineSchemePointEquiv (A p) χ ≫ j) ≫ D = affineSchemePointEquiv (A p) (χ.comp g) ≫ j
  rw [Category.assoc, h, ← Category.assoc, ← affineSchemePointEquiv_comap]
  rfl

/-- The compact deck transformation fixes a point over a double branch
value exactly when its scalar has cube equal to one. The reverse
direction uses nonvanishing of the secondary coordinate on the fibre. -/
theorem compactEisenstein_doubleBranch_fixed_iff (i : Fin 4)
    (x : schemeComplexPoints (compactPeriodOver .eisenstein p hp))
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) x = finiteParameterPoint (p (.inl i)))
    (ζ : ℂ) (hζ : ζ ^ CoverType.eisenstein.coverDegree = 1) :
    compactPeriodDeckPointMap .eisenstein p hp ζ hζ x = x ↔ ζ ^ 3 = 1 := by
  constructor
  · intro hfix
    let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
    obtain ⟨χ, rfl⟩ := exists_chartPoint p hp x (p (.inl i)) hx
    have ht : χ (algebraMap ℂ[X] (A p) X) = p (.inl i) :=
      finiteParameterPoint_injective ((chartPoint_projection p hp χ).symm.trans hx)
    have hw := chartPoint_w_sq p χ
    rw [ht] at hw
    have hw₀ : χ (chartW p) ≠ 0 := fun hz => doubleBranch_Q_ne_zero p hp i (by simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hw.symm)
    rw [chartPoint_deck p hp ζ hζ χ] at hfix
    have he := congrArg (fun h : affineComplexPoints (A p) => h (chartW p)) (chartPoint_injective p hp hfix)
    change χ (eisensteinAffineDeck p hp ζ hζ (chartW p)) = χ (chartW p) at he
    rw [eisensteinAffineDeck_w, map_mul, χ.commutes] at he
    exact mul_right_cancel₀ hw₀ (he.trans (one_mul _).symm)
  · intro hlocal
    exact compactPeriod_branchPoint_fixed .eisenstein p hp (.inl i) x hx ζ (by
      simpa only [ramificationIndex, branchExponent, CoverType.coverDegree, CoverType.firstExponent] using hlocal)

#print axioms compactEisenstein_doubleBranch_fixed_iff

end

end MumfordUpstream.CyclicPeriodCompactCurve
