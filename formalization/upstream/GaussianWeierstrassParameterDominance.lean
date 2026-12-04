import MumfordUpstream.GaussianWeierstrassProjective
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Every nonzero parameter occurs on the original marked Weierstrass
chart, so the parameter is dominant on each compact graph model. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.PiExponent OAI.PiExponentSeshadri.Projective
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem exists_weierstrassCharacter_parameter (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    ∃ χ : affineComplexPoints (WeierstrassOpenRing p), χ (weierstrassParameterUnit p) = c := by
  obtain ⟨a,ha⟩ := (Set.finite_range p).exists_notMem
  have hbranch (j : IncidenceIndex) : p j - a ≠ 0 :=
    sub_ne_zero.mpr fun h => ha ⟨j,h⟩
  let P₄ := ∏ j : Fin 4, (p (.inl j) - a) ^ 3
  let D := P₄ * (2 : ℂ) ^ 2 * (2 - 1)
  have hP₄ : P₄ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero 3 (hbranch (.inl j))
  have hD : D ≠ 0 := by dsimp [D]; norm_num [hP₄]
  let v : Fin 5 → ℂ := ![3 * a,3 * a ^ 2,a ^ 3,2,c * D]
  let φ : WeierstrassBase →ₐ[ℂ] ℂ := MvPolynomial.aeval v
  have ht (z : ℂ) : φ (incidence z) = (z - a) ^ 3 := by
    simp only [φ, incidence, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C]
    change z ^ 3 - (3 * a) * z ^ 2 + (3 * a ^ 2) * z - a ^ 3 = (z - a) ^ 3
    ring
  have hX : φ (MvPolynomial.X 4) = c * D := MvPolynomial.aeval_X _ _
  have hS : φ (MvPolynomial.X 3) = 2 := MvPolynomial.aeval_X _ _
  have hI : φ (incidenceProduct p) ≠ 0 := by
    rw [incidenceProduct, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => (ht (p j)).symm ▸ pow_ne_zero 3 (hbranch j)
  let F := MvPolynomial.X 4 ^ 3 +
    (incidenceProduct p * (MvPolynomial.X 3 ^ 3 * (MvPolynomial.X 3 - 1) ^ 3)) * MvPolynomial.X 4
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (φ F) (by decide : 0 < 2)
  have he : (weierstrassEquation p).eval₂ φ.toRingHom y = 0 := by
    change ((X : WeierstrassBase[X]) ^ 2 - C F).eval₂ φ.toRingHom y = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    exact hy
  let ψ : WeierstrassRing p →ₐ[ℂ] ℂ := AdjoinRoot.liftAlgHom (weierstrassEquation p) φ y he
  have hψ (w : WeierstrassBase) : ψ (AdjoinRoot.of (weierstrassEquation p) w) = φ w :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hden : IsUnit (ψ (weierstrassDenominator p)) := by
    apply isUnit_iff_ne_zero.mpr
    change ψ (AdjoinRoot.of (weierstrassEquation p)
      (incidenceProduct p * (MvPolynomial.X 3 * (MvPolynomial.X 3 - 1)) * MvPolynomial.X 4)) ≠ 0
    rw [hψ, map_mul, map_mul, map_mul, map_sub, map_one, hX, hS]
    exact mul_ne_zero (mul_ne_zero hI (by norm_num)) (mul_ne_zero hc hD)
  let χ : affineComplexPoints (WeierstrassOpenRing p) :=
    IsLocalization.Away.liftAlgHom (weierstrassDenominator p) hden
  have hOpen (w : WeierstrassBase) : χ (openBase p w) = φ w := by
    change χ (algebraMap (WeierstrassRing p) _ (AdjoinRoot.of (weierstrassEquation p) w)) = _
    dsimp only [χ]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact hψ w
  have hD' : χ (openBase p (firstIncidenceProduct p * MvPolynomial.X 3 ^ 2 *
      (MvPolynomial.X 3 - 1))) = D := by
    rw [hOpen]
    simp only [firstIncidenceProduct, map_mul, map_prod, map_pow, map_sub, map_one, ht, hS, P₄, D]
  refine ⟨χ,?_⟩
  have hh := congrArg χ (weierstrassParameterUnit_mul_denominator p)
  rw [map_mul, hD', hOpen, hX] at hh
  exact mul_right_cancel₀ hD hh

private theorem aeval_injective_of_specializations {A : Type} [CommRing A] [Algebra ℂ A] (z : A)
    (hCharacter : ∀ c : ℂ, c ≠ 0 → ∃ χ : A →ₐ[ℂ] ℂ, χ z = c) :
    Function.Injective (Polynomial.aeval z : ℂ[X] →ₐ[ℂ] A) := by
  let a : ℂ[X] →ₐ[ℂ] A := Polynomial.aeval z
  change Function.Injective a
  suffices h : ∀ q : ℂ[X], a q = 0 → q = 0 by
    intro f g hfg
    apply sub_eq_zero.mp
    apply h (f-g)
    exact (map_sub a f g).trans (sub_eq_zero.mpr hfg)
  intro q hq
  by_contra hne
  obtain ⟨c,hc⟩ := ((Polynomial.rootSet_finite (p := q) ℂ).insert (0 : ℂ)).exists_notMem
  have hc₀ : c ≠ 0 := fun h => hc (Set.mem_insert_iff.mpr (Or.inl h))
  obtain ⟨χ,hχ⟩ := hCharacter c hc₀
  change (Polynomial.aeval z : ℂ[X] →ₐ[ℂ] A) q = 0 at hq
  have hEval := Polynomial.aeval_algHom_apply (R := ℂ) (A := A) (B := ℂ) χ z q
  have he : q.eval c = 0 := by
    rw [hχ, hq, map_zero] at hEval
    exact hEval
  exact hc (Set.mem_insert_iff.mpr (Or.inr (Polynomial.mem_rootSet.mpr ⟨hne,he⟩)))

theorem weierstrassParameter_aeval_injective (p : IncidenceIndex → ℂ) :
    Function.Injective (Polynomial.aeval (↑(weierstrassParameterUnit p) : WeierstrassOpenRing p) :
      ℂ[X] →ₐ[ℂ] WeierstrassOpenRing p) :=
  aeval_injective_of_specializations (A := WeierstrassOpenRing p) (weierstrassParameterUnit p)
    (exists_weierstrassCharacter_parameter p)

theorem finiteParameterChart_isDominant : IsDominant finiteParameterChartOver.left := by
  let : IsOpenImmersion finiteParameterChartOver.left := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  let G := PolyGrade ℂ Bool
  have hX : MvPolynomial.X false ∈ HomogeneousIdeal.irrelevant G :=
    HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : 0 < (1 : ℕ)) (poly_X_mem false)
  have hn : MvPolynomial.X false ∉ (⊥ : HomogeneousIdeal G) := by
    intro h
    change MvPolynomial.X false ∈ (⊥ : HomogeneousIdeal G).toIdeal at h
    rw [HomogeneousIdeal.toIdeal_bot] at h
    exact MvPolynomial.X_ne_zero false (Ideal.mem_bot.mp h)
  let η : ProjectiveSpectrum G := ⟨⊥, Ideal.isPrime_bot, fun h => hn (h hX)⟩
  have hη : η ∈ (finiteParameterChartOver.left).opensRange := by
    change η ∈ (ProjectiveLine.chartMap ℂ false).opensRange
    rw [ProjectiveLine.chartMap_opensRange, Proj.mem_basicOpen]
    exact hn
  rw [Scheme.Hom.mem_opensRange] at hη
  refine ⟨(dense_iff_closure_eq.mpr ?_).mono (Set.singleton_subset_iff.mpr hη)⟩
  apply Set.eq_univ_of_forall
  intro q
  apply (ProjectiveSpectrum.le_iff_mem_closure G η q).mp
  change (⊥ : HomogeneousIdeal G) ≤ q.asHomogeneousIdeal
  exact bot_le

theorem gaussianWeierstrassParameter_isDominant (p : IncidenceIndex → ℂ) :
    IsDominant (gaussianWeierstrassParameter p).left := by
  unfold gaussianWeierstrassParameter
  rw [unitParameterMorphism_eq_finite, Over.comp_left, affineAlgHomOverSpecEquiv_left]
  let : IsDominant finiteParameterChartOver.left := finiteParameterChart_isDominant
  let a : ℂ[X] →ₐ[ℂ] WeierstrassOpenRing p :=
    Polynomial.aeval (↑(weierstrassParameterUnit p) : WeierstrassOpenRing p)
  let : IsDominant (Spec.map (CommRingCat.ofHom a.toRingHom)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap a.toRingHom)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    intro q hq
    have hzero : a q = 0 := hq
    have h : q = 0 := weierstrassParameter_aeval_injective p (hzero.trans (map_zero a).symm)
    simpa only [h] using (nilradical ℂ[X]).zero_mem
  exact inferInstanceAs (IsDominant (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ finiteParameterChartOver.left))

theorem gaussianMarkedModelParameter_isDominant (p : IncidenceIndex → ℂ)
    {W : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (π : W ⟶ MumfordUpstream.GaussianWeierstrassProjective.gaussianWeierstrassProjective p)
    (v : affineSchemeOver ℂ (WeierstrassOpenRing p) ⟶ W)
    (h : v ≫ π = MumfordUpstream.GaussianWeierstrassProjective.gaussianWeierstrassProjectiveOpen p) :
    IsDominant (π ≫ MumfordUpstream.GaussianWeierstrassProjective.gaussianWeierstrassProjectiveParameter p).left := by
  open MumfordUpstream.GaussianWeierstrassProjective in
  have e : v ≫ π ≫ gaussianWeierstrassProjectiveParameter p = gaussianWeierstrassParameter p := by
    rw [← Category.assoc, h, gaussianWeierstrassProjectiveOpen_parameter]
  let : IsDominant (v.left ≫ (π ≫
      MumfordUpstream.GaussianWeierstrassProjective.gaussianWeierstrassProjectiveParameter p).left) := by
    rw [← Over.comp_left, e]
    exact gaussianWeierstrassParameter_isDominant p
  exact IsDominant.of_comp v.left _

#print axioms exists_weierstrassCharacter_parameter
#print axioms weierstrassParameter_aeval_injective
#print axioms gaussianWeierstrassParameter_isDominant
#print axioms gaussianMarkedModelParameter_isDominant

end
end MumfordUpstream.GaussianWeierstrassScheme
