import MumfordUpstream.GaussianFixedQuarticFibre
import MumfordUpstream.ProjectiveFibreInvolution
import Mumford.GaussianQuarticMonicChart
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-! The fixed quartic double cover is integral on the marked affine chart.
Moving one branch root of the monic cubic gives an Eisenstein specialization. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.DoubleSolid Mumford.QuadraticCover
open Mumford.PolynomialParameter MvPolynomial
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev A := MvPolynomial (Fin 3) ℂ

private def movingCubicCoefficient (l r : ℂ) : Fin 3 → ℂ[X] :=
  ![Polynomial.C (l + 2 * r) + Polynomial.X,
    Polynomial.C (2 * l * r + r^2) + Polynomial.C (2 * r) * Polynomial.X,
    Polynomial.C (l * r^2) + Polynomial.C (r^2) * Polynomial.X]

private abbrev movingCubicSpecialization (l r : ℂ) : A →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval (movingCubicCoefficient l r)

private theorem movingCubicSpecialization_incidence (l r z : ℂ) :
    movingCubicSpecialization l r (monicIncidencePolynomial z) =
      (Polynomial.C (z - l) - Polynomial.X) * Polynomial.C ((z - r)^2) := by
  simp only [movingCubicSpecialization, monicIncidencePolynomial, map_sub, map_add, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_apply,
    movingCubicCoefficient, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_self, RingHom.id_apply, map_pow, map_ofNat]
  ring

private theorem movingCubicSpecialization_right (p : IncidenceIndex → ℂ) (l : ℂ) :
    movingCubicSpecialization l (p (.inr 0)) (monicIncidenceProduct p Sum.inr) = 0 := by
  simp only [map_prod, movingCubicSpecialization_incidence]
  apply Finset.prod_eq_zero (i := (0 : Fin 4)) (Finset.mem_univ _)
  simp

private theorem movingCubicSpecialization_left (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃ g : ℂ[X], g.coeff 0 ≠ 0 ∧
      movingCubicSpecialization (p (.inl 0)) (p (.inr 0)) (monicIncidenceProduct p Sum.inl) =
        Polynomial.X * g := by
  let l := p (.inl 0)
  let r := p (.inr 0)
  let q (i : Fin 4) :=
    (Polynomial.C (p (.inl i) - l) - Polynomial.X) * Polynomial.C ((p (.inl i) - r)^2)
  let g : ℂ[X] := -Polynomial.C ((l - r)^2) * ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, q i
  have hzero : (Polynomial.eval 0 g) ≠ 0 := by
    simp only [g, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_mul]
    apply mul_ne_zero
    · exact neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr (hp.ne (by decide))))
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      simp only [q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, sub_zero]
      have hi₀ : i ≠ 0 := Finset.ne_of_mem_erase hi
      exact mul_ne_zero (sub_ne_zero.mpr (hp.ne (fun h => hi₀ (Sum.inl.inj h))))
        (pow_ne_zero 2 (sub_ne_zero.mpr (hp.ne (by simp))))
  refine ⟨g, ?_, ?_⟩
  · rwa [Polynomial.coeff_zero_eq_eval_zero]
  · simp only [map_prod, movingCubicSpecialization_incidence]
    change (∏ i, q i) = Polynomial.X * g
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ (0 : Fin 4))]
    simp only [g, q, l, sub_self, map_zero, zero_sub]
    ring

/-- The exact quadratic equation of the quartic pencil is irreducible on
the marked monic chart whenever its first block has nonzero coefficient. -/
theorem quarticMonicChart_rootEquation_irreducible
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {a u : ℂ} (ha : a ≠ 0) (hu : u ≠ 0)
    (v : ℂ) :
    Irreducible (rootEquation (C a * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp)
      (branchQuarticPencil p u v))) := by
  let φ := movingCubicSpecialization (p (.inl 0)) (p (.inr 0))
  obtain ⟨g, hg, hLeft⟩ := movingCubicSpecialization_left p hp
  have hRight := movingCubicSpecialization_right p (p (.inl 0))
  let b : ℂ[X] := Polynomial.C (a*u) * g
  have hB : b.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero] at hg ⊢
    simpa only [b, Polynomial.eval_mul, Polynomial.eval_C] using mul_ne_zero (mul_ne_zero ha hu) hg
  let r := C a * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp) (branchQuarticPencil p u v)
  apply Polynomial.Monic.irreducible_of_irreducible_map φ.toRingHom (rootEquation r)
    (Polynomial.monic_X_pow_sub_C r (by decide))
  have hSpec : φ r = Polynomial.X * b := by
    dsimp only [r]
    rw [quarticOnMonicChart_incidence]
    simp only [map_mul, map_add, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, φ,
      Algebra.algebraMap_self, RingHom.id_apply, hLeft, hRight, mul_zero, add_zero, b]
    ring
  simp only [rootEquation, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  change Irreducible (Polynomial.X ^ 2 - Polynomial.C (φ r))
  rw [hSpec]
  exact quadraticParameterPolynomial_irreducible b hB

theorem localizedRootAlgebra_isDomain {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R[X]] (r d : R) (hr : Irreducible (rootEquation r)) (hd : d ≠ 0) :
    IsDomain (LocalizedRootAlgebra r d) := by
  let : IsDomain (RootAlgebra r) := AdjoinRoot.isDomain_of_prime hr.prime
  have hinj : Function.Injective (AdjoinRoot.of (rootEquation r)) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by simp [rootEquation, Polynomial.degree_X_pow_sub_C])
  have hdenom : localizedDenominator r d ≠ 0 := by
    change AdjoinRoot.of (rootEquation r) d ≠ 0
    exact fun h => hd (hinj (h.trans (map_zero _).symm))
  exact IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (localizedDenominator r d)) (S := LocalizedRootAlgebra r d)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hdenom))

theorem quarticMonicChart_localizedRootAlgebra_isDomain
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {a u : ℂ} (ha : a ≠ 0) (hu : u ≠ 0)
    (v : ℂ) (d : A) (hd : d ≠ 0) :
    IsDomain (LocalizedRootAlgebra
      (C a * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp) (branchQuarticPencil p u v)) d) := by
  let r : A := C a * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp) (branchQuarticPencil p u v)
  have hr : Irreducible (rootEquation r) := quarticMonicChart_rootEquation_irreducible p hp ha hu v
  exact localizedRootAlgebra_isDomain r d hr hd

theorem gaussianFixedQuarticFibreRing_isDomain
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ}
    (hc : c ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    IsDomain (FibreRing (gaussianFixedEllipticCoordinate p c) s) := by
  let : IsDomain (LocalizedRootAlgebra
      (C (c*s*(s-1)) * quarticOnMonicChart (cubicIncidenceLinearEquiv p hp)
        (branchQuarticPencil p (c^2*s) (s-1))) (gaussianFixedQuarticDenominator p s)) :=
    quarticMonicChart_localizedRootAlgebra_isDomain p hp
      (mul_ne_zero (mul_ne_zero hc hs) (sub_ne_zero.mpr hs₁))
      (mul_ne_zero (pow_ne_zero 2 hc) hs) (s-1) _
      (gaussianFixedQuarticDenominator_ne_zero p s hs hs₁)
  let e := gaussianFixedQuarticFibreEquiv p hp c s
  exact e.injective.isDomain e.toRingHom

/-- The affine specialization is the scheme fibre over the finite
parameter point of the projective line. -/
def gaussianFixedQuarticFibreSpecIso (p : IncidenceIndex → ℂ) (c s : ℂ) :
    affineSchemeOver ℂ (FibreRing (gaussianFixedEllipticCoordinate p c) s) ≅
      actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s) := by
  let u := gaussianFixedEllipticCoordinate p c
  let j := finiteParameterChartOver.left
  let : IsOpenImmersion j := OAI.PiExponent.ProjectiveLine.chartMap_isOpenImmersion ℂ false
  let b := Spec.map (CommRingCat.ofHom (Polynomial.aeval s : ℂ[X] →ₐ[ℂ] ℂ).toRingHom)
  have hMono : IsPullback b (𝟙 _) j (b ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have h := (specialization_isPullback u s).paste_vert hMono
  rw [Category.comp_id] at h
  let h' : IsPullback (Spec.map (CommRingCat.ofHom (specialization u s).toRingHom))
      (affineSchemeOver ℂ (FibreRing u s)).hom (gaussianFixedEllipticParameter p c).left
      (finiteParameterPoint s).left := h
  exact Over.isoMk h'.isoPullback h'.isoPullback_hom_snd

/-- Every indicated scalar fibre of the fixed Gaussian chart is integral,
including scalar fibres outside the smooth locus. -/
theorem gaussianFixedQuarticFibre_isIntegral
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ}
    (hc : c ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    IsIntegral (actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s)).left := by
  let R := FibreRing (gaussianFixedEllipticCoordinate p c) s
  let : IsDomain R := gaussianFixedQuarticFibreRing_isDomain p hp hc hs hs₁
  let : IsIntegral (Spec (.of R)) := inferInstance
  let : IsIntegral ((Over.forget _).obj (affineSchemeOver ℂ R)) := inferInstanceAs (IsIntegral (Spec (.of R)))
  let E := (Over.forget _).mapIso (gaussianFixedQuarticFibreSpecIso p c s)
  let : Nonempty ((actualComplexFibre (gaussianFixedEllipticParameter p c) (finiteParameterPoint s)).left) :=
    ⟨E.hom (genericPoint (Spec (.of R)))⟩
  exact isIntegral_of_isOpenImmersion E.inv

#print axioms quarticMonicChart_rootEquation_irreducible
#print axioms quarticMonicChart_localizedRootAlgebra_isDomain
#print axioms gaussianFixedQuarticFibreRing_isDomain
#print axioms gaussianFixedQuarticFibre_isIntegral

end
end MumfordUpstream.GaussianWeierstrassScheme
