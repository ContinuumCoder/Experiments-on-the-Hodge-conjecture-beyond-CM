import MumfordUpstream.GaussianQuarticFibreIntegrality

/-! The projection from the line cut out by one branch hyperplane in
each block is an actual dominant map on the marked quartic chart. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.DoubleSolid Mumford.QuadraticCover
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open MvPolynomial
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev A := MvPolynomial (Fin 3) ℂ

abbrev gaussianQuarticChartRadicand (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ) : A :=
  C (c*s*(s-1)) * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp)
    (branchQuarticPencil p (c^2*s) (s-1))

abbrev FixedQuarticMarkedChart (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ) :=
  LocalizedRootAlgebra (gaussianQuarticChartRadicand p hp c s) (gaussianFixedQuarticDenominator p s)

theorem gaussianFixedQuarticDenominator_eq (p : IncidenceIndex → ℂ) (s : ℂ) :
    gaussianFixedQuarticDenominator p s =
      monicIncidenceProduct p Sum.inl * monicIncidenceProduct p Sum.inr * (C s * (C s - 1)) := by
  unfold gaussianFixedQuarticDenominator
  rw [gaussianFixedNormalizedDenominator_separation]
  change (Polynomial.aeval (C s : A)) _ = _
  simp only [map_mul, map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

theorem gaussianQuarticFirstBranch_dvd_denominator (p : IncidenceIndex → ℂ) (s : ℂ) :
    monicIncidencePolynomial (p (.inl 0)) ∣ gaussianFixedQuarticDenominator p s := by
  let f := monicIncidencePolynomial (p (.inl 0))
  have hf : f ∣ monicIncidenceProduct p Sum.inl :=
    Finset.dvd_prod_of_mem (fun j : Fin 4 => monicIncidencePolynomial (p (.inl j))) (Finset.mem_univ (0 : Fin 4))
  rw [gaussianFixedQuarticDenominator_eq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hf _) _

theorem gaussianQuarticFirstBranch_isUnit (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ) :
    IsUnit (algebraMap A (FixedQuarticMarkedChart p hp c s) (monicIncidencePolynomial (p (.inl 0)))) :=
  isUnit_of_dvd_unit (map_dvd _ (gaussianQuarticFirstBranch_dvd_denominator p s)) (localizedBase_isUnit _ _)

def gaussianQuarticLineCoordinate (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ) :
    FixedQuarticMarkedChart p hp c s :=
  algebraMap A _ (monicIncidencePolynomial (p (.inr 0))) *
    (↑((gaussianQuarticFirstBranch_isUnit p hp c s).unit⁻¹) : FixedQuarticMarkedChart p hp c s)

theorem gaussianQuarticLineCoordinate_mul_branch (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (c s : ℂ) :
    gaussianQuarticLineCoordinate p hp c s *
        algebraMap A _ (monicIncidencePolynomial (p (.inl 0))) =
      algebraMap A _ (monicIncidencePolynomial (p (.inr 0))) := by
  let U := (gaussianQuarticFirstBranch_isUnit p hp c s).unit
  have hU : (↑U : FixedQuarticMarkedChart p hp c s) =
      algebraMap A _ (monicIncidencePolynomial (p (.inl 0))) :=
    (gaussianQuarticFirstBranch_isUnit p hp c s).unit_spec
  have h : (↑U⁻¹ : FixedQuarticMarkedChart p hp c s) *
      algebraMap A _ (monicIncidencePolynomial (p (.inl 0))) = 1 :=
    (congrArg (fun v : FixedQuarticMarkedChart p hp c s => (↑U⁻¹ : FixedQuarticMarkedChart p hp c s) * v)
      hU.symm).trans U.inv_mul
  rw [gaussianQuarticLineCoordinate, mul_assoc, h, mul_one]

private theorem exists_cubicEvaluations (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (t : ℂ) (ht : t ≠ 0) :
    ∃ φ : A →ₐ[ℂ] ℂ, φ (monicIncidencePolynomial (p (.inl 0))) = 1 ∧
      φ (monicIncidencePolynomial (p (.inr 0))) = t ∧
      ∀ j, φ (monicIncidencePolynomial (p j)) ≠ 0 := by
  let l := p (.inl 0)
  let r := p (.inr 0)
  have hlr : r-l ≠ 0 := sub_ne_zero.mpr (hp.ne (by decide))
  let w := (t-1) / (r-l)
  let q (z : ℂ) := (z-l) * (z-r)
  let banned (j : IncidenceIndex) := -(q (p j) * p j + 1 + w*(p j-l)) / q (p j)
  obtain ⟨u, hu⟩ := (Set.finite_range banned).exists_notMem
  let x : Fin 3 → ℂ := ![l+r-u, l*r-u*(l+r)+w, -1-u*l*r+w*l]
  let φ : A →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  have hEval (z : ℂ) : φ (monicIncidencePolynomial z) = q z * (z+u) + 1 + w*(z-l) := by
    simp only [φ, monicIncidencePolynomial, map_add, map_sub, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    change z^3 - (l+r-u)*z^2 + (l*r-u*(l+r)+w)*z - (-1-u*l*r+w*l) = _
    dsimp only [q]
    ring
  have hL : φ (monicIncidencePolynomial l) = 1 := by rw [hEval]; simp [q]
  have hR : φ (monicIncidencePolynomial r) = t := by
    rw [hEval]
    simp only [q, sub_self, mul_zero, zero_mul, zero_add, w, div_mul_cancel₀ _ hlr]
    ring
  refine ⟨φ, hL, hR, ?_⟩
  intro j hzero
  by_cases hlj : j = .inl 0
  · subst j
    exact one_ne_zero (hL.symm.trans hzero)
  by_cases hrj : j = .inr 0
  · subst j
    exact ht (hR.symm.trans hzero)
  have hq : q (p j) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hp.ne hlj))
    (sub_ne_zero.mpr (hp.ne hrj))
  rw [hEval] at hzero
  apply hu
  refine ⟨j, ?_⟩
  change -(q (p j) * p j + 1 + w*(p j-l)) / q (p j) = u
  apply (div_eq_iff hq).mpr
  linear_combination -hzero

/-- Every nonzero plane parameter has a complex point of the marked
quartic double cover. -/
theorem gaussianQuarticLineCoordinate_specializes (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (c : ℂ) {s : ℂ} (hs : s ≠ 0) (hs₁ : s ≠ 1) (t : ℂ) (ht : t ≠ 0) :
    ∃ χ : FixedQuarticMarkedChart p hp c s →ₐ[ℂ] ℂ, χ (gaussianQuarticLineCoordinate p hp c s) = t := by
  obtain ⟨φ, hL, hR, hBranch⟩ := exists_cubicEvaluations p hp t ht
  let a := gaussianQuarticChartRadicand p hp c s
  let d := gaussianFixedQuarticDenominator p s
  have hd : IsUnit (φ d) := by
    apply isUnit_iff_ne_zero.mpr
    dsimp only [d]
    rw [gaussianFixedQuarticDenominator_eq]
    have hC (z : ℂ) : φ (C z) = z := φ.commutes z
    simp only [map_mul, map_sub, map_one, map_prod, hC]
    exact mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hBranch (.inl j)))
        (Finset.prod_ne_zero_iff.mpr (fun j _ => hBranch (.inr j))))
      (mul_ne_zero hs (sub_ne_zero.mpr hs₁))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (φ a) (by decide : 0 < 2)
  let χ := localizedRootLift a d φ y hy hd
  refine ⟨χ, ?_⟩
  have hχ := congrArg χ (gaussianQuarticLineCoordinate_mul_branch p hp c s)
  have hBase (v : A) : χ (algebraMap A (FixedQuarticMarkedChart p hp c s) v) = φ v :=
    localizedRootLift_base a d φ y hy hd v
  rw [map_mul, hBase, hBase, hL, hR, mul_one] at hχ
  exact hχ

def gaussianQuarticLineProjection (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c s : ℂ) :
    affineSchemeOver ℂ (FixedQuarticMarkedChart p hp c s) ⟶ compactPeriodParameterLine :=
  affineAlgHomOverSpecEquiv ℂ _ _ (Polynomial.aeval (gaussianQuarticLineCoordinate p hp c s)) ≫
    finiteParameterChartOver

/-- Projection to the plane pencil through the branch line is dominant
on the marked affine chart. -/
theorem gaussianQuarticLineProjection_isDominant
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) {s : ℂ} (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    IsDominant (gaussianQuarticLineProjection p hp c s).left := by
  let R := FixedQuarticMarkedChart p hp c s
  let z := gaussianQuarticLineCoordinate p hp c s
  let f : ℂ[X] →ₐ[ℂ] R := Polynomial.aeval z
  have hf (q : ℂ[X]) (hq : f q = 0) : q = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := ((Polynomial.rootSet_finite (p := q) ℂ).insert (0 : ℂ)).exists_notMem
    have ht₀ : t ≠ 0 := fun h => ht (Set.mem_insert_iff.mpr (Or.inl h))
    obtain ⟨χ, hχ⟩ := gaussianQuarticLineCoordinate_specializes p hp c hs hs₁ t ht₀
    have he := Polynomial.aeval_algHom_apply (R := ℂ) (A := R) (B := ℂ) χ z q
    change q.eval (χ z) = χ (f q) at he
    rw [hq, map_zero, hχ] at he
    exact ht (Set.mem_insert_iff.mpr (Or.inr (Polynomial.mem_rootSet.mpr ⟨hne, he⟩)))
  let : IsDominant (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap f.toRingHom)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    intro q hq
    have hzero : f q = 0 := hq
    simpa only [hf q hzero] using (nilradical ℂ[X]).zero_mem
  let : IsDominant finiteParameterChartOver.left := finiteParameterChart_isDominant
  rw [gaussianQuarticLineProjection, Over.comp_left, affineAlgHomOverSpecEquiv_left]
  exact inferInstanceAs (IsDominant (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ finiteParameterChartOver.left))

#print axioms gaussianQuarticLineCoordinate_specializes
#print axioms gaussianQuarticLineProjection_isDominant

end
end MumfordUpstream.GaussianWeierstrassScheme
