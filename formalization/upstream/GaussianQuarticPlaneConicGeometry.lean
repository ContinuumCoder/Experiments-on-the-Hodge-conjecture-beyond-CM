import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mumford.QuadraticParameterIntegral
import Mumford.BranchConicDiscriminant
import MumfordUpstream.GaussianQuarticSlopeFibre

/-! Integrality of the marked plane and the finite exceptional set
for the literal slope fibres. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic Mumford.DoubleSolid Mumford.QuadraticCover Mumford.PolynomialParameter
open Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open MvPolynomial
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)

theorem finiteType_localizedRootAlgebra {A : Type} [CommRing A] [Nontrivial A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (a d : A) : Algebra.FiniteType ℂ (LocalizedRootAlgebra a d) := by
  let _ : Algebra.FiniteType A (RootAlgebra a) := inferInstance
  let _ : Algebra.FiniteType ℂ (RootAlgebra a) :=
    Algebra.FiniteType.trans (S := A) (inferInstance : Algebra.FiniteType ℂ A) inferInstance
  exact inferInstanceAs (Algebra.FiniteType ℂ (Localization.Away (localizedDenominator a d)))

private theorem slopeRestriction_eval (y u x : ℂ) (F : MonicPlaneCoordinates) :
    (affineSlopeLineRestriction y u F).eval x = eval ![y+u*x,x] F := by
  let φ : ℂ[X] →ₐ[ℂ] ℂ := Polynomial.aeval x
  have h : φ.comp (affineSlopeLineRestriction y u) = aeval ![y+u*x,x] := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, affineSlopeLineRestriction, aeval_X]
    fin_cases i
    · change φ (Polynomial.C y + Polynomial.C u * Polynomial.X) = y+u*x
      simp [φ]
    · change φ Polynomial.X = x
      exact Polynomial.aeval_X _
  exact DFunLike.congr_fun h F

/-- For a cofinite set of slopes the marked radial line still has
nonempty intersection with the original marked affine plane. -/
theorem gaussianQuarticSlopeDenominator_cofinite_nonzero
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {s t : ℂ} (hs : s ≠ 0)
    (hs₁ : s ≠ 1) (ht : t ≠ 0) (y : ℂ) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ u ∉ bad, (gaussianQuarticSlopeDenominator p s t y u).eval 1 ≠ 0 := by
  let β (z : ℂ) := (z-l p)*(z-r p)
  let κ (z : ℂ) := 1 + (z-l p)*((t-1)/(r p-l p))
  let banned (i : IncidenceIndex) := p i - y + κ (p i)/β (p i)
  refine ⟨Set.range banned, Set.finite_range _, ?_⟩
  intro u hu
  let E := MvPolynomial.eval ![l p+r p+y+u,1]
  have hF (i : IncidenceIndex) :
      E (monicPlaneRestriction (l p) (r p) t (monicIncidencePolynomial (p i))) ≠ 0 := by
    by_cases hl : i = .inl 0
    · subst i
      rw [monicPlaneRestriction_left]
      simp [E]
    by_cases hr : i = .inr 0
    · subst i
      rw [monicPlaneRestriction_right _ _ _ (hp.ne (by decide))]
      simpa [E] using ht
    have hβ : β (p i) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hp.ne hl)) (sub_ne_zero.mpr (hp.ne hr))
    have hR := monicPlaneRestriction_affine_branchForm (l p) (r p) t (p i) (hp.ne (by decide))
    rw [hR]
    intro hZ
    simp only [E, map_mul, map_add, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hZ
    apply hu
    refine ⟨i, ?_⟩
    change p i - y + κ (p i)/β (p i) = u
    have hDiv : κ (p i)/β (p i) = u - (p i-y) := by
      apply (div_eq_iff hβ).mpr
      dsimp only [κ, β]
      linear_combination hZ
    rw [hDiv]
    ring
  rw [slopeRestriction_eval]
  simp only [mul_one]
  let φ := monicPlaneRestriction (l p) (r p) t
  have hC (z : ℂ) : φ (C z) = C z := φ.commutes z
  change E (φ (gaussianFixedQuarticDenominator p s)) ≠ 0
  rw [gaussianFixedQuarticDenominator_eq]
  simp only [monicIncidenceProduct, map_mul φ, map_sub φ, map_one φ, map_prod φ, hC,
    map_mul E, map_sub E, map_one E, map_prod E, E, MvPolynomial.eval_C]
  exact mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hF (.inl j)))
      (Finset.prod_ne_zero_iff.mpr (fun j _ => hF (.inr j))))
    (mul_ne_zero hs (sub_ne_zero.mpr hs₁))

/-- A nonzero restriction of the residual cubic to the fixed branch
line gives one Eisenstein specialization of the double plane. -/
theorem gaussianQuarticMarkedPlane_isDomain
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s t : ℂ}
    (hc : c ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1) (ht : t ≠ 0)
    (hres : monicBranchLineCoordinates p (gaussianQuarticPlaneResidual p c s t) ≠ 0) :
    IsDomain (GaussianQuarticMarkedPlane p hp c s t) := by
  let a := gaussianQuarticPlaneRadicand p hp c s t
  let d := gaussianQuarticPlaneDenominator p s t
  obtain ⟨bad,hbad,hGood⟩ := gaussianQuarticSlopeDenominator_cofinite_nonzero p hp hs hs₁ ht 0
  obtain ⟨u,hu⟩ := hbad.exists_notMem
  have hDen : d ≠ 0 := fun h => (hGood u hu) (by simp [gaussianQuarticSlopeDenominator, d, h])
  obtain ⟨y,hy⟩ := (Polynomial.rootSet_finite
    (p := monicBranchLineCoordinates p (gaussianQuarticPlaneResidual p c s t)) ℂ).exists_notMem
  let φ := affineSlopeLineRestriction (l p+r p+y) 0
  let P := Polynomial.C (c*s*(s-1)) * φ (gaussianQuarticPlaneResidual p c s t)
  have hScale : c*s*(s-1) ≠ 0 := mul_ne_zero (mul_ne_zero hc hs) (sub_ne_zero.mpr hs₁)
  have hP : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C]
    apply mul_ne_zero hScale
    change (affineSlopeLineRestriction _ 0 _).eval 0 ≠ 0
    rw [slopeRestriction_eval, mul_zero, add_zero, ← monicBranchLineCoordinates_eval]
    exact fun hz => hy (Polynomial.mem_rootSet.mpr ⟨hres,hz⟩)
  apply localizedRootAlgebra_isDomain a d _ hDen
  apply Polynomial.Monic.irreducible_of_irreducible_map φ.toRingHom (rootEquation a)
    (Polynomial.monic_X_pow_sub_C a (by decide))
  have hA : φ a = Polynomial.X * P := by
    simp only [a, gaussianQuarticPlaneRadicand_factor, map_mul φ]
    have hX : φ (X 1) = Polynomial.X := aeval_X _ _
    have hC : φ (C (c*s*(s-1))) = Polynomial.C (c*s*(s-1)) := φ.commutes _
    rw [hX,hC]
    dsimp only [P]
    ac_rfl
  simp only [rootEquation, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  change Irreducible (Polynomial.X ^ 2 - Polynomial.C (φ a))
  rw [hA]
  exact quadraticParameterPolynomial_irreducible P hP

/-- The actual slope coordinate takes every value outside a finite
set on the marked plane. -/
theorem gaussianQuarticSlopeCoordinate_cofinite_specializes
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) {s t : ℂ}
    (hs : s ≠ 0) (hs₁ : s ≠ 1) (ht : t ≠ 0) (y : ℂ) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ u ∉ bad,
      ∃ χ : GaussianQuarticMarkedPlane p hp c s t →ₐ[ℂ] ℂ,
        χ (gaussianQuarticSlopeCoordinate p hp c s t y) = u := by
  obtain ⟨bad,hBad,h⟩ := gaussianQuarticSlopeDenominator_cofinite_nonzero p hp hs hs₁ ht y
  refine ⟨bad,hBad,fun u hu => ?_⟩
  let a := gaussianQuarticPlaneRadicand p hp c s t
  let d := gaussianQuarticPlaneDenominator p s t
  let φ : MonicPlaneCoordinates →ₐ[ℂ] ℂ := MvPolynomial.aeval ![l p+r p+y+u,1]
  have hD : IsUnit (φ d) := by
    apply isUnit_iff_ne_zero.mpr
    have hD' := h u hu
    rw [slopeRestriction_eval, mul_one] at hD'
    exact hD'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (φ a) (by decide : 0 < 2)
  let χ := localizedRootLift a d φ w hw hD
  have hBase (v : MonicPlaneCoordinates) : χ (algebraMap MonicPlaneCoordinates _ v) = φ v :=
    localizedRootLift_base a d φ w hw hD v
  have hMul := congrArg χ (gaussianQuarticSlopeCoordinate_mul_branch p hp c s t y)
  rw [map_mul χ, hBase, hBase] at hMul
  refine ⟨χ, ?_⟩
  simpa only [φ, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply, mul_one, add_sub_cancel_left]
    using hMul

theorem gaussianQuarticSlopeProjection_isDominant
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (c : ℂ) {s t : ℂ}
    (hs : s ≠ 0) (hs₁ : s ≠ 1) (ht : t ≠ 0) (y : ℂ) :
    IsDominant (gaussianQuarticSlopeProjection p hp c s t y).left := by
  obtain ⟨bad,hBad,hSur⟩ := gaussianQuarticSlopeCoordinate_cofinite_specializes p hp c hs hs₁ ht y
  let R := GaussianQuarticMarkedPlane p hp c s t
  let z := gaussianQuarticSlopeCoordinate p hp c s t y
  let f : ℂ[X] →ₐ[ℂ] R := Polynomial.aeval z
  have hf (q : ℂ[X]) (hq : f q = 0) : q = 0 := by
    by_contra hne
    obtain ⟨u,hu⟩ := ((Polynomial.rootSet_finite (p := q) ℂ).union hBad).exists_notMem
    obtain ⟨χ,hχ⟩ := hSur u (fun h => hu (Or.inr h))
    have he := Polynomial.aeval_algHom_apply (R := ℂ) (A := R) (B := ℂ) χ z q
    change q.eval (χ z) = χ (f q) at he
    rw [hq, map_zero, hχ] at he
    exact hu (Or.inl (Polynomial.mem_rootSet.mpr ⟨hne, he⟩))
  let _ : IsDominant (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap f.toRingHom)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    intro q hq
    have hzero : f q = 0 := hq
    simpa only [hf q hzero] using (nilradical ℂ[X]).zero_mem
  let _ : IsDominant finiteParameterChartOver.left := finiteParameterChart_isDominant
  rw [gaussianQuarticSlopeProjection, Over.comp_left, affineAlgHomOverSpecEquiv_left]
  exact inferInstanceAs (IsDominant (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ finiteParameterChartOver.left))

#print axioms finiteType_localizedRootAlgebra
#print axioms gaussianQuarticMarkedPlane_isDomain
#print axioms gaussianQuarticSlopeProjection_isDominant

end
end MumfordUpstream.GaussianWeierstrassScheme
