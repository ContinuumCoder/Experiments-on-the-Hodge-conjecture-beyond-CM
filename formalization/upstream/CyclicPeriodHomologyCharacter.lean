import MumfordUpstream.CyclicPeriodAnalyticDeckCocycle
import MumfordUpstream.CyclicPeriodSingularWordNaturality
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The cyclic character projector on actual compact singular homology
with coefficients extended to a subfield of the complex numbers. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (K : Subfield ℂ)

/-- Extend a complex-valued rational period functional to a coefficient subfield. -/
def extendedPeriodFunctional {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℂ) : K ⊗[ℚ] V →ₗ[K] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • f
      map_add' := fun a b => add_smul a b f
      map_smul' := fun a b => mul_smul a b f }

@[simp]
private theorem extendedPeriodFunctional_tmul {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℂ) (a : K) (v : V) :
    extendedPeriodFunctional K f (a ⊗ₜ[ℚ] v) = a • f v := by
  simp [extendedPeriodFunctional]

private def cyclicAverage {V : Type} [AddCommGroup V] [Module K V]
    (T : Module.End K V) (d : ℕ) (z : K) : Module.End K V :=
  (d : K)⁻¹ • ∑ k ∈ Finset.range d, z ^ k • T ^ k

private theorem cyclicAverage_eigen {V : Type} [AddCommGroup V] [Module K V]
    (T : Module.End K V) {d : ℕ} (hd : d ≠ 0) (hT : T ^ d = 1)
    (z : K) (hz : z^d = 1) (v : V) :
    T (cyclicAverage K T d z v) = z⁻¹ • cyclicAverage K T d z v := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hd] at hz
    exact zero_ne_one hz
  let term (k : ℕ) : V := z^k • (T ^ k) v
  have hPeriod : term d = term 0 := by simp [term, hz, hT]
  have hShift : (∑ k ∈ Finset.range d, term (k+1)) = ∑ k ∈ Finset.range d, term k := by
    have h := Finset.sum_range_succ' term d
    rw [Finset.sum_range_succ, hPeriod] at h
    exact add_right_cancel h.symm
  have hStep (k : ℕ) : T (term k) = z⁻¹ • term (k+1) := by
    change T (z^k • (T^k) v) = z⁻¹ • (z^(k+1) • (T^(k+1)) v)
    rw [map_smul, smul_smul, pow_succ' (T : Module.End K V), Module.End.mul_apply,
      pow_succ' z, inv_mul_cancel_left₀ hz0]
  simp only [cyclicAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  change T ((d : K)⁻¹ • ∑ k ∈ Finset.range d, term k) =
    z⁻¹ • ((d : K)⁻¹ • ∑ k ∈ Finset.range d, term k)
  rw [map_smul, map_sum]
  simp_rw [hStep]
  rw [← Finset.smul_sum, hShift, smul_comm]

private theorem cyclicAverage_preserves_functional
    {V : Type} [AddCommGroup V] [Module K V] (T : Module.End K V)
    {d : ℕ} (hd : d ≠ 0) (z : K) (hz : z ≠ 0) (f : V →ₗ[K] ℂ)
    (v : V) (hPower : ∀ k : ℕ, f ((T^k) v) = (z⁻¹)^k • f v) :
    f (cyclicAverage K T d z v) = f v := by
  have hTerm (k : ℕ) : f (z^k • (T^k) v) = f v := by
    rw [map_smul, hPower, smul_smul, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_smul]
  simp only [cyclicAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  change f ((d : K)⁻¹ • ∑ k ∈ Finset.range d, z^k • (T^k) v) = _
  rw [map_smul, map_sum]
  simp_rw [hTerm]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr hd

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

abbrev compactPeriodRationalH1 :=
  (Evaluation.singularScalarChains (R := ℚ) (schemePointSpace (compactPeriodOver b p hp))).homology 1

abbrev compactPeriodScalarH1 :=
  K ⊗[ℚ] (compactPeriodRationalH1 b p hp)

abbrev compactPeriodDeckPointMap (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :=
  schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom

/-- Covariant deck action on compact singular homology after scalar extension
from the actual rational chain complex. -/
def compactPeriodHomologyDeck (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    Module.End K (compactPeriodScalarH1 K b p hp) :=
  (singularHomologyPushforward (R := ℚ) (compactPeriodDeckPointMap b p hp ζ hζ) 1).hom.baseChange K

private abbrev rationalH1Functor : TopCat.{0} ⥤ ModuleCat ℚ :=
  TopCat.toSSet ⋙ ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1

theorem deckPointMap_comp (ζ ω : ℂ) (hζ : ζ^b.coverDegree = 1)
    (hω : ω^b.coverDegree = 1) :
    compactPeriodDeckPointMap b p hp ζ hζ ≫ compactPeriodDeckPointMap b p hp ω hω =
      compactPeriodDeckPointMap b p hp (ζ*ω) (by rw [mul_pow, hζ, hω, one_mul]) := by
  rw [← schemeComplexPointsFunctor.map_comp]
  congr 1
  apply CategoryTheory.Over.OverMorphism.ext
  exact congrArg Iso.hom (compactPeriodDeck_trans b p hp ζ ω hζ hω)

theorem compactPeriodHomologyDeck_one : compactPeriodHomologyDeck K b p hp 1 (one_pow _) = 1 := by
  have h : (compactPeriodDeckOver b p hp 1 (one_pow _)).hom = 𝟙 _ := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact congrArg Iso.hom (compactPeriodDeck_one b p hp)
  show ((rationalH1Functor.map (compactPeriodDeckPointMap b p hp 1 (one_pow _))).hom).baseChange K = 1
  rw [compactPeriodDeckPointMap, h, schemeComplexPointsFunctor.map_id, rationalH1Functor.map_id]
  exact LinearMap.baseChange_one (A := K) ℚ (compactPeriodRationalH1 b p hp)

private theorem homologyDeck_mul (ζ ω : ℂ) (hζ : ζ^b.coverDegree = 1)
    (hω : ω^b.coverDegree = 1) :
    compactPeriodHomologyDeck K b p hp (ζ*ω) (by rw [mul_pow, hζ, hω, one_mul]) =
      compactPeriodHomologyDeck K b p hp ω hω * compactPeriodHomologyDeck K b p hp ζ hζ := by
  let F := rationalH1Functor
  change (F.map (compactPeriodDeckPointMap b p hp (ζ*ω) _)).hom.baseChange K =
    (F.map (compactPeriodDeckPointMap b p hp ω hω)).hom.baseChange K *
      (F.map (compactPeriodDeckPointMap b p hp ζ hζ)).hom.baseChange K
  rw [← deckPointMap_comp b p hp ζ ω hζ hω, Functor.map_comp]
  exact LinearMap.baseChange_comp (A := K) _ _

private theorem homologyDeck_congr {ζ ω : ℂ} (hζ : ζ^b.coverDegree = 1)
    (hω : ω^b.coverDegree = 1) (h : ζ = ω) :
    compactPeriodHomologyDeck K b p hp ζ hζ = compactPeriodHomologyDeck K b p hp ω hω := by
  subst ω
  rfl

theorem compactPeriodHomologyDeck_pow (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (n : ℕ) :
    (compactPeriodHomologyDeck K b p hp ζ hζ)^n =
      compactPeriodHomologyDeck K b p hp (ζ^n) (by rw [pow_right_comm, hζ, one_pow]) := by
  induction n with
  | zero => simpa only [pow_zero] using (compactPeriodHomologyDeck_one K b p hp).symm
  | succ n ih =>
    rw [pow_succ, ih]
    exact (homologyDeck_mul K b p hp ζ (ζ^n) hζ (by rw [pow_right_comm, hζ, one_pow])).symm.trans
      (homologyDeck_congr K b p hp _ _ (pow_succ' ζ n).symm)

theorem compactPeriodHomologyDeck_order (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    (compactPeriodHomologyDeck K b p hp ζ hζ)^b.coverDegree = 1 := by
  rw [compactPeriodHomologyDeck_pow]
  exact (homologyDeck_congr K b p hp _ (one_pow _) hζ).trans (compactPeriodHomologyDeck_one K b p hp)

/-- Character projection with the deck generator fixed independently of
the character value. -/
def compactPeriodHomologyCharacterProjection (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (z : K) :
    Module.End K (compactPeriodScalarH1 K b p hp) :=
  cyclicAverage K (compactPeriodHomologyDeck K b p hp ζ hζ) b.coverDegree z

theorem compactPeriodHomologyCharacterProjection_apply (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
    (z : K) (v : compactPeriodScalarH1 K b p hp) :
    compactPeriodHomologyCharacterProjection K b p hp ζ hζ z v =
      (b.coverDegree : K)⁻¹ • ∑ k ∈ Finset.range b.coverDegree,
        z^k • (compactPeriodHomologyDeck K b p hp ζ hζ ^ k) v := by
  simp only [compactPeriodHomologyCharacterProjection, cyclicAverage,
    LinearMap.smul_apply, LinearMap.sum_apply]

/-- The inverse-character projection for a deck scalar in the chosen subfield. -/
def compactPeriodInverseHomologyProjection (z : K) (hz : (z : ℂ)^b.coverDegree = 1) :
    Module.End K (compactPeriodScalarH1 K b p hp) :=
  compactPeriodHomologyCharacterProjection K b p hp z hz z

theorem compactPeriodHomologyCharacterProjection_eigen (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
    (z : K) (hz : z^b.coverDegree = 1) (v : compactPeriodScalarH1 K b p hp) :
    compactPeriodHomologyDeck K b p hp ζ hζ
        (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z v) =
      z⁻¹ • compactPeriodHomologyCharacterProjection K b p hp ζ hζ z v := by
  have hD := compactPeriodHomologyDeck_order K b p hp ζ hζ
  exact cyclicAverage_eigen K _ b.coverDegree_ne_zero hD z hz v

/-- Character averaging on a genuine homology eigenvector is either
the identity or zero. -/
theorem compactPeriodHomologyCharacterProjection_of_eigen (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
    (z w : K) (hz : z^b.coverDegree = 1) (hw : w^b.coverDegree = 1)
    (v : compactPeriodScalarH1 K b p hp)
    (hv : compactPeriodHomologyDeck K b p hp ζ hζ v = w • v) :
    compactPeriodHomologyCharacterProjection K b p hp ζ hζ z v =
      if z*w = 1 then v else 0 := by
  let T := compactPeriodHomologyDeck K b p hp ζ hζ
  have hPow (n : ℕ) : (T^n) v = w^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,map_smul,hv,smul_smul,pow_succ]
  rw [compactPeriodHomologyCharacterProjection_apply]
  change ((b.coverDegree : K)⁻¹) • ∑ k ∈ Finset.range b.coverDegree, z^k • (T^k) v = _
  simp_rw [hPow,smul_smul,← mul_pow]
  rw [← Finset.sum_smul]
  by_cases h : z*w = 1
  · rw [if_pos h,h]
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr b.coverDegree_ne_zero) v
  · rw [if_neg h]
    have hSum : ∑ k ∈ Finset.range b.coverDegree, (z*w)^k = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr h)
      rw [geom_sum_mul,mul_pow,hz,hw,one_mul,sub_self]
    rw [hSum,zero_smul,smul_zero]

/-- The range of the character projection lies in the inverse eigenspace
of the algebraic deck generator on compact singular homology. -/
theorem compactPeriodInverseHomologyProjection_eigen (z : K) (hz : (z : ℂ)^b.coverDegree = 1)
    (v : compactPeriodScalarH1 K b p hp) :
    compactPeriodHomologyDeck K b p hp z hz (compactPeriodInverseHomologyProjection K b p hp z hz v) =
      z⁻¹ • compactPeriodInverseHomologyProjection K b p hp z hz v := by
  have hzK : z ^ b.coverDegree = 1 := by exact Subtype.ext hz
  exact compactPeriodHomologyCharacterProjection_eigen K b p hp z hz z hzK v

private theorem word_evaluation_rotated {b : CoverType} {p : IncidenceIndex → ℂ}
    {X : TopCat.{0}} (j : unbranchedPeriodSpace b p ⟶ X)
    (c : Representatives.singularCocycles (ModuleCat.of ℚ ℂ) X 1)
    (hc : RestrictsToPeriodPrimitives j c (fun _ => 1))
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) {x y : unbranchedCover b p}
    (W : CoverPeriodWord x y) :
    let L := ChainDual.singularDegreewiseChainDualEquiv (ModuleCat.of ℚ ℂ) X 1 c.val
    L (W.singularChain (unbranchedPeriodRotate b p ζ hζ ≫ j)) =
      ζ⁻¹ * L (W.singularChain j) := by
  induction W with
  | nil => simp [CoverPeriodWord.singularChain]
  | segment γ =>
    have h := periodPathCocycleValue_deckRotate ζ hζ j c (fun _ => 1)
      (fun _ _ => differentiableAt_const _) hc γ.toTopPath
    change periodPathCocycleValue (unbranchedPeriodRotate b p ζ hζ ≫ j) c γ.toTopPath =
      ζ⁻¹ * periodPathCocycleValue j c γ.toTopPath
    unfold periodPathCocycleValue at h ⊢
    rw [Category.assoc] at h
    exact h
  | append W Z hW hZ =>
    simp only [CoverPeriodWord.singularChain, map_add]
    rw [hW,hZ,mul_add]
  | reverse W hW =>
    simp only [CoverPeriodWord.singularChain, map_neg]
    rw [hW,mul_neg]

/-- The inverse-character projection retains the actual (dt/y) periods of
the rational closed words. Evaluation is extended from rational chains. -/
theorem compactPeriodInverseHomologyProjection_evaluation (z : K) (hz : (z : ℂ)^b.coverDegree = 1)
    (c : Representatives.singularCocycles (ModuleCat.of ℚ ℂ)
      (schemePointSpace (compactPeriodOver b p hp)) 1)
    (hc : RestrictsToPeriodPrimitives (unbranchedPeriodInclusion b p hp) c (fun _ => 1))
    (W : ClosedPeriodWord b p) :
    let P := schemePointSpace (compactPeriodOver b p hp)
    let j := unbranchedPeriodInclusion b p hp
    let E := extendedPeriodFunctional K
      (Evaluation.singularEvaluation (ModuleCat.of ℚ ℂ) P 1
        (Representatives.singularClass (ModuleCat.of ℚ ℂ) P 1 c))
    E (compactPeriodInverseHomologyProjection K b p hp z hz ((1 : K) ⊗ₜ[ℚ] W.singularClass j)) =
      W.2.integralOne := by
  let Q := ModuleCat.of ℚ ℂ
  let P := schemePointSpace (compactPeriodOver b p hp)
  let j := unbranchedPeriodInclusion b p hp
  let α := Representatives.singularClass Q P 1 c
  let E := extendedPeriodFunctional K (Evaluation.singularEvaluation Q P 1 α)
  let v : compactPeriodScalarH1 K b p hp := (1 : K) ⊗ₜ[ℚ] W.singularClass j
  have he : E v = W.2.integralOne := by
    rw [show v = (1 : K) ⊗ₜ[ℚ] W.singularClass j from rfl, extendedPeriodFunctional_tmul, one_smul]
    exact W.singularEvaluation_eq_integralOne j c hc
  have hz0 : z ≠ 0 := by
    intro h
    simp only [h, ZeroMemClass.coe_zero, zero_pow b.coverDegree_ne_zero, zero_ne_one] at hz
  have hPowers (k : ℕ) : E ((compactPeriodHomologyDeck K b p hp z hz ^ k) v) = (z⁻¹)^k • E v := by
    rw [compactPeriodHomologyDeck_pow]
    let u := (z : ℂ)^k
    have hu : u^b.coverDegree = 1 := by dsimp [u]; rw [pow_right_comm, hz, one_pow]
    change E (compactPeriodHomologyDeck K b p hp u hu ((1 : K) ⊗ₜ[ℚ] W.singularClass j)) =
      (z⁻¹)^k • E v
    rw [compactPeriodHomologyDeck, LinearMap.baseChange_tmul, extendedPeriodFunctional_tmul, one_smul]
    change Evaluation.singularEvaluation Q P 1 α
        (singularHomologyPushforward (R := ℚ) (compactPeriodDeckPointMap b p hp u hu) 1
          (W.singularClass j)) = _
    rw [W.singularClass_pushforward]
    change Evaluation.singularEvaluation Q P 1 α
        (W.singularClass (unbranchedPeriodInclusion b p hp ≫
          schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp u hu).hom)) = _
    rw [unbranchedPeriodInclusion_deck]
    have hr (f : unbranchedPeriodSpace b p ⟶ P) :
        Evaluation.singularEvaluation Q P 1 α (W.singularClass f) =
          ChainDual.singularDegreewiseChainDualEquiv Q P 1 c.val (W.2.singularChain f) := by
      rw [ClosedPeriodWord.singularClass, Evaluation.singularEvaluation_class_class]
      rfl
    have h := word_evaluation_rotated j c hc u hu W.2
    have hv : E v = Evaluation.singularEvaluation Q P 1 α (W.singularClass j) := by
      simp only [E, v, extendedPeriodFunctional_tmul, one_smul]
      rfl
    have hScalar : (((z⁻¹)^k : K) : ℂ) = u⁻¹ := by
      change K.subtype ((z⁻¹)^k) = u⁻¹
      rw [map_pow, map_inv₀, inv_pow]
      rfl
    change _ = (((z⁻¹)^k : K) : ℂ) * E v
    rw [hr, hScalar, hv, hr]
    exact h
  exact (cyclicAverage_preserves_functional K _ b.coverDegree_ne_zero z hz0 E v hPowers).trans he

#print axioms compactPeriodInverseHomologyProjection_eigen
#print axioms compactPeriodInverseHomologyProjection_evaluation

end

end MumfordUpstream.CyclicPeriodCompactCurve
