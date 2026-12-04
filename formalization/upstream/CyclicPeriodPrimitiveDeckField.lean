import MumfordUpstream.CyclicPeriodPrimitiveAlbanese
import MumfordUpstream.CyclicPeriodCanonicalDeckClass
import MumfordUpstream.RationalAbelianActions
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! The Gaussian and Eisenstein fields act on the actual primitive Albanese
factor via the restriction of the deck pullback of the covering curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Polynomial Mumford Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CMAbelianVariety.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem primitiveDeckFactor_eq_cyclotomic (b : CoverType) :
    primitiveDeckFactor b = cyclotomic b.coverDegree ℚ := by
  cases b
  · change X ^ 2 + 1 = cyclotomic 4 ℚ
    rw [show (4 : ℕ) = 2 ^ (1 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  · exact (cyclotomic_six ℚ).symm

instance (b : CoverType) : Fact (Irreducible (primitiveDeckFactor b)) := by
  rw [primitiveDeckFactor_eq_cyclotomic]
  exact ⟨cyclotomic.irreducible_rat (by cases b <;> decide)⟩

/-- `ℚ(i)` for the degree-four cover and `ℚ(ζ₆)` for the degree-six cover,
presented by their primitive cyclotomic polynomials. -/
abbrev PrimitiveDeckField (b : CoverType) := AdjoinRoot (primitiveDeckFactor b)

theorem primitiveDeckFactor_eval₂ {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) :
    (primitiveDeckFactor b).eval₂ (algebraMap ℚ K) z = 0 := by
  let : NeZero (b.coverDegree : K) := ⟨Nat.cast_ne_zero.mpr b.coverDegree_ne_zero⟩
  rw [← Polynomial.eval_map, primitiveDeckFactor_eq_cyclotomic, map_cyclotomic]
  exact (isRoot_cyclotomic_iff.mpr hz)

/-- Comparison with any realization of the primitive root, including either
of the complex embeddings used by the period comparison. -/
def primitiveDeckFieldEmbedding {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) : PrimitiveDeckField b →ₐ[ℚ] K :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) z (primitiveDeckFactor_eval₂ b z hz)

@[simp] theorem primitiveDeckFieldEmbedding_root {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) :
    primitiveDeckFieldEmbedding b z hz (AdjoinRoot.root (primitiveDeckFactor b)) = z :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The complex embedding used to orient the positive holomorphic line in
the conductor-seven Gaussian comparison. -/
def gaussianNegativeComplexEmbedding : PrimitiveDeckField .gaussian →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℂ) (-Complex.I) (by
    change (X ^ 2 + 1 : ℚ[X]).eval₂ (algebraMap ℚ ℂ) (-Complex.I) = 0
    simp [Complex.I_sq])

@[simp] theorem gaussianNegativeComplexEmbedding_root :
    gaussianNegativeComplexEmbedding (AdjoinRoot.root (primitiveDeckFactor .gaussian)) = -Complex.I :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem gaussianNegativeComplexEmbedding_tower :
    letI : Algebra (PrimitiveDeckField .gaussian) ℂ := gaussianNegativeComplexEmbedding.toRingHom.toAlgebra
    IsScalarTower ℚ (PrimitiveDeckField .gaussian) ℂ := by
  letI : Algebra (PrimitiveDeckField .gaussian) ℂ := gaussianNegativeComplexEmbedding.toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun x => (gaussianNegativeComplexEmbedding.commutes x).symm

theorem primitiveDeckField_finrank (b : CoverType) : finrank ℚ (PrimitiveDeckField b) = 2 := by
  rw [show finrank ℚ (PrimitiveDeckField b) = (primitiveDeckFactor b).natDegree from
    finrank_quotient_span_eq_natDegree]
  rw [primitiveDeckFactor_eq_cyclotomic, natDegree_cyclotomic]
  cases b <;> decide

/-- The root comparison is an isomorphism when the chosen ambient field is
quadratic, so the field action can be used with that same field model. -/
def primitiveDeckFieldEquiv {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) (hK : finrank ℚ K = 2) :
    PrimitiveDeckField b ≃ₐ[ℚ] K := by
  let F := primitiveDeckFieldEmbedding b z hz
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  let : FiniteDimensional ℚ (PrimitiveDeckField b) := Module.finite_of_finrank_pos (by rw [primitiveDeckField_finrank]; decide)
  refine AlgEquiv.ofBijective F ⟨F.injective, ?_⟩
  change Function.Surjective F.toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℚ (PrimitiveDeckField b) = finrank ℚ K by rw [hK, primitiveDeckField_finrank])).mp F.injective

@[simp] theorem primitiveDeckFieldEquiv_root {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (b : CoverType) (z : K) (hz : IsPrimitiveRoot z b.coverDegree) (hK : finrank ℚ K = 2) :
    primitiveDeckFieldEquiv b z hz hK (AdjoinRoot.root (primitiveDeckFactor b)) = z := by
  change primitiveDeckFieldEmbedding b z hz (AdjoinRoot.root (primitiveDeckFactor b)) = z
  simp

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev C := compactPeriodVariety b p hp
private abbrev T := compactPeriodRationalDeck b p hp ζ hζ
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev H := compactPeriodPrimitiveHodgeStructure b p hp ζ hζ

local instance : Module ℚ (compactPeriodBettiH1 b p hp) := Module.compHom _ (algebraMap ℚ ℂ)
local instance : IsScalarTower ℚ ℂ (compactPeriodBettiH1 b p hp) := IsScalarTower.of_compHom ℚ ℂ _

theorem compactPeriodRationalDeck_commutes_projector : T b p hp ζ hζ * P b p hp ζ hζ =
    P b p hp ζ hζ * T b p hp ζ hζ := by
  unfold P compactPeriodRationalPrimitiveProjector
  simpa only [map_mul, aeval_X] using congrArg (aeval (T b p hp ζ hζ))
    (mul_comm X (primitiveDeckProjectorPolynomial b))

/-- The original deck pullback restricted to the same rational projector image. -/
def compactPeriodPrimitiveDeck : End ℚ (P b p hp ζ hζ).range :=
  let P := P b p hp ζ hζ
  let T := T b p hp ζ hζ
  (T.comp P.range.subtype).codRestrict P.range fun x => by
    obtain ⟨y,hy⟩ := x.property
    refine ⟨T y, ?_⟩
    change P (T y) = T x.val
    rw [← hy]
    exact LinearMap.congr_fun (compactPeriodRationalDeck_commutes_projector b p hp ζ hζ).symm y

@[simp] theorem compactPeriodPrimitiveDeck_val (x : (P b p hp ζ hζ).range) :
    (compactPeriodPrimitiveDeck b p hp ζ hζ x).val = T b p hp ζ hζ x.val := rfl

private theorem aeval_primitiveDeck_val (q : ℚ[X]) (x : (P b p hp ζ hζ).range) :
    ((aeval (compactPeriodPrimitiveDeck b p hp ζ hζ) q) x).val =
      (aeval (T b p hp ζ hζ) q) x.val := by
  let U := compactPeriodPrimitiveDeck b p hp ζ hζ
  have hPow (n : ℕ) : ((U ^ n) x).val = (T b p hp ζ hζ ^ n) x.val := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply]; exact congrArg (T b p hp ζ hζ) ih
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hq, hr]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Submodule.coe_smul]
    exact congrArg (a • ·) (hPow n)

theorem compactPeriodPrimitiveDeck_quadratic :
    aeval (compactPeriodPrimitiveDeck b p hp ζ hζ) (primitiveDeckFactor b) = 0 := by
  ext x
  change ((aeval (compactPeriodPrimitiveDeck b p hp ζ hζ) (primitiveDeckFactor b)) x).val = 0
  rw [aeval_primitiveDeck_val]
  have hle : (P b p hp ζ hζ).range ≤ (aeval (T b p hp ζ hζ) (primitiveDeckFactor b)).ker :=
    le_of_eq (compactPeriodRationalPrimitiveProjector_range b p hp ζ hζ)
  exact hle x.property

theorem compactPeriodPrimitiveDeck_isHodgeMap :
    IsHodgeMap (H b p hp ζ hζ) (H b p hp ζ hζ) (compactPeriodPrimitiveDeck b p hp ζ hζ) := by
  let D := compactPeriodPrimitiveDeck b p hp ζ hζ
  let i := (P b p hp ζ hζ).range.subtype
  let T := T b p hp ζ hζ
  have hi : i.comp D = T.comp i := rfl
  intro x hx
  change (i.baseChange ℂ) ((D.baseChange ℂ) x) ∈ (canonicalH1 (C b p hp)).holomorphic
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hi, LinearMap.baseChange_comp,
    LinearMap.comp_apply]
  exact compactPeriodRationalDeck_isHodgeMap b p hp ζ hζ _
    (compactPeriodPrimitiveHodgeInclusion b p hp ζ hζ x hx)

private theorem primitiveDeckIdeal_zero (q : ℚ[X]) (hq : q ∈ Ideal.span {primitiveDeckFactor b}) :
    aeval (compactPeriodPrimitiveDeck b p hp ζ hζ) q = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
  rw [map_mul, compactPeriodPrimitiveDeck_quadratic, zero_mul]

/-- The induced action of the quadratic field on the original primitive summand. -/
def compactPeriodPrimitiveDeckFieldAction : PrimitiveDeckField b →ₐ[ℚ] End ℚ (P b p hp ζ hζ).range :=
  Ideal.Quotient.liftₐ _ (aeval (compactPeriodPrimitiveDeck b p hp ζ hζ)) (primitiveDeckIdeal_zero b p hp ζ hζ)

@[simp] theorem compactPeriodPrimitiveDeckFieldAction_mk (q : ℚ[X]) :
    compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ (AdjoinRoot.mk (primitiveDeckFactor b) q) =
      aeval (compactPeriodPrimitiveDeck b p hp ζ hζ) q := Ideal.Quotient.lift_mk _ _ _

@[simp] theorem compactPeriodPrimitiveDeckFieldAction_root :
    compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ (AdjoinRoot.root (primitiveDeckFactor b)) =
      compactPeriodPrimitiveDeck b p hp ζ hζ := by
  rw [← AdjoinRoot.mk_X, compactPeriodPrimitiveDeckFieldAction_mk, aeval_X]

private theorem aeval_primitiveDeck_isHodgeMap (q : ℚ[X]) :
    IsHodgeMap (H b p hp ζ hζ) (H b p hp ζ hζ) (aeval (compactPeriodPrimitiveDeck b p hp ζ hζ) q) := by
  let D := compactPeriodPrimitiveDeck b p hp ζ hζ
  let Dℂ := D.baseChange ℂ
  let W := (H b p hp ζ hζ).holomorphic
  intro x hx
  change ((aeval D q).baseChange ℂ) x ∈ W
  have hc : (aeval D q).baseChange ℂ = aeval Dℂ q :=
    (aeval_algHom_apply (Module.End.baseChangeHom ℚ ℂ (P b p hp ζ hζ).range) D q).symm
  rw [hc]
  clear hc
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem hq hr
  | monomial n a =>
    have hPow (m : ℕ) : (Dℂ ^ m) x ∈ W := by
      induction m with
      | zero => simpa using hx
      | succ m ih =>
        rw [pow_succ', End.mul_apply]
        exact compactPeriodPrimitiveDeck_isHodgeMap b p hp ζ hζ _ ih
    rw [aeval_monomial, End.mul_apply, IsScalarTower.algebraMap_apply ℚ ℂ,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, End.one_apply]
    exact W.smul_mem _ (hPow n)

theorem compactPeriodPrimitiveDeckFieldAction_isHodgeMap (a : PrimitiveDeckField b) :
    IsHodgeMap (H b p hp ζ hζ) (H b p hp ζ hζ) (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ a) := by
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [compactPeriodPrimitiveDeckFieldAction_mk]
  exact aeval_primitiveDeck_isHodgeMap b p hp ζ hζ q

private theorem primitiveRange_nontrivial (h : IsPrimitiveRoot ζ b.coverDegree) :
    Nontrivial (P b p hp ζ hζ).range := by
  let C := C b p hp
  let P := P b p hp ζ hζ
  let e : Complexification (C.rationalCohomology 1) ≃ₗ[ℂ] compactPeriodBettiH1 b p hp :=
    bettiComplexificationEquiv C 1
  let S := schemePointSpace C.toOver
  let j := Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) (ModuleCat.of ℂ ℂ) S 1
  obtain ⟨a, ha, _, hdeck, _⟩ := exists_compactFirstInverseDeckHodgeClass b p hp
  let α : compactPeriodBettiH1 b p hp := j.toLinearEquiv a
  have ha' : α ≠ 0 := by
    intro hz
    apply ha
    exact j.toLinearEquiv.injective (hz.trans (map_zero j.toLinearEquiv).symm)
  have hmem : α ∈ compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹ := by
    change (compactPeriodBettiH1Deck b p hp ζ hζ).hom α - ζ⁻¹ • α = 0
    exact sub_eq_zero.mpr (hdeck ζ hζ)
  have hr := compactPeriodRationalPrimitiveProjector_complex_range b p hp ζ hζ h
  change ((e.conjAlgEquiv ℚ) (P.baseChange ℂ)).range = _ at hr
  have hm : α ∈ ((e.conjAlgEquiv ℚ) (P.baseChange ℂ)).range := by
    rw [hr]
    exact Submodule.mem_sup_right hmem
  have hnz : P ≠ 0 := by
    intro hz
    rw [hz, LinearMap.baseChange_zero, map_zero, LinearMap.range_zero] at hm
    exact ha' hm
  obtain ⟨v, hv⟩ : ∃ v, P v ≠ 0 := by
    by_contra! hz
    exact hnz (LinearMap.ext hz)
  exact ⟨⟨⟨P v, ⟨v,rfl⟩⟩, 0, fun he => hv (congrArg Subtype.val he)⟩⟩

/-- The same quadratic field acts on actual rational `H¹` of the split factor. -/
def compactPeriodRealizedDeckFieldAction (B : CMKnownResults.CM.HodgeRealization (H b p hp ζ hζ)) :
    PrimitiveDeckField b →ₐ[ℚ] H1End B.abelianVariety :=
  (B.comparison.conjAlgEquiv ℚ).toAlgHom.comp (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ)

theorem compactPeriodRealizedDeckFieldAction_root (B : CMKnownResults.CM.HodgeRealization (H b p hp ζ hζ))
    (x : (P b p hp ζ hζ).range) :
    compactPeriodRealizedDeckFieldAction b p hp ζ hζ B (AdjoinRoot.root (primitiveDeckFactor b))
      (B.comparison x) = B.comparison (compactPeriodPrimitiveDeck b p hp ζ hζ x) := by
  simp [compactPeriodRealizedDeckFieldAction, LinearEquiv.conjAlgEquiv_apply]

theorem compactPeriodRealizedDeckFieldAction_quadratic (B : CMKnownResults.CM.HodgeRealization (H b p hp ζ hζ)) :
    aeval (compactPeriodRealizedDeckFieldAction b p hp ζ hζ B (AdjoinRoot.root (primitiveDeckFactor b)))
      (primitiveDeckFactor b) = 0 := by
  change aeval ((B.comparison.conjAlgEquiv ℚ).toAlgHom
    (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ (AdjoinRoot.root (primitiveDeckFactor b))))
      (primitiveDeckFactor b) = 0
  rw [compactPeriodPrimitiveDeckFieldAction_root, Polynomial.aeval_algHom_apply,
    compactPeriodPrimitiveDeck_quadratic, map_zero]

/-- A faithful action on the actual primitive factor by algebraic group
endomorphisms up to isogeny. The root has exactly the original restricted
deck action in Betti cohomology. -/
theorem compactPeriodRealizedDeckFieldAction_algebraic (B : CMKnownResults.CM.HodgeRealization (H b p hp ζ hζ))
    (h : IsPrimitiveRoot ζ b.coverDegree) :
    let ρ := compactPeriodRealizedDeckFieldAction b p hp ζ hζ B
    Function.Injective ρ ∧ ∃ Θ : PrimitiveDeckField b →ₐ[ℚ] RationalGroupEnd B.abelianVariety,
      Function.Injective Θ ∧ ∀ a, rationalGroupEndH1 B.abelianVariety (Θ a) = MulOpposite.op (ρ a) := by
  let ρ := compactPeriodRealizedDeckFieldAction b p hp ζ hζ B
  let A := B.abelianVariety
  let e := B.comparison
  let : Nontrivial (P b p hp ζ hζ).range := primitiveRange_nontrivial b p hp ζ hζ h
  have hρ : Function.Injective ρ := by
    have h₀ : Function.Injective (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ) :=
      (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ).injective
    exact (e.conjAlgEquiv ℚ).injective.comp h₀
  have he (x : Complexification (A.variety.rationalCohomology 1)) :
      e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x) = x := by
    have hi := congrArg (LinearMap.baseChange ℂ) e.comp_symm
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hi
    exact DFunLike.congr_fun hi x
  have hcomp (a : PrimitiveDeckField b) (x : Complexification (A.variety.rationalCohomology 1)) :
      (ρ a).baseChange ℂ x = e.toLinearMap.baseChange ℂ
        ((compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ a).baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x)) := by
    change (e.conjAlgEquiv ℚ (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ a)).baseChange ℂ x = _
    rw [LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have h₁₀ (a : PrimitiveDeckField b) (x) (hx : x ∈ A.h1Holomorphic) :
      (ρ a).baseChange ℂ x ∈ A.h1Holomorphic := by
    rw [hcomp]
    apply (B.holomorphic _).mpr
    apply compactPeriodPrimitiveDeckFieldAction_isHodgeMap
    apply (B.holomorphic _).mp
    rwa [he]
  have h₀₁ (a : PrimitiveDeckField b) (x) (hx : x ∈ A.h1Antiholomorphic) :
      (ρ a).baseChange ℂ x ∈ A.h1Antiholomorphic := by
    rw [hcomp]
    apply (B.antiholomorphic _).mpr
    apply (compactPeriodPrimitiveDeckFieldAction_isHodgeMap b p hp ζ hζ a).map_antiholomorphic
    apply (B.antiholomorphic _).mp
    rwa [he]
  obtain ⟨Θ, hΘ, _⟩ := algebraizeRationalFieldAction A ρ h₁₀ h₀₁
  refine ⟨hρ, Θ, ?_, hΘ⟩
  intro a c hac
  exact hρ (MulOpposite.op_injective ((hΘ a).symm.trans ((congrArg (rationalGroupEndH1 A) hac).trans (hΘ c))))

#print axioms primitiveDeckFactor_eq_cyclotomic
#print axioms compactPeriodPrimitiveDeck_quadratic
#print axioms compactPeriodRealizedDeckFieldAction_root
#print axioms compactPeriodRealizedDeckFieldAction_quadratic
#print axioms compactPeriodRealizedDeckFieldAction_algebraic

end

end MumfordUpstream.CyclicPeriodCompactCurve
