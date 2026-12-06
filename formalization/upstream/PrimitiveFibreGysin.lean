import MumfordUpstream.ProjectiveGysinComplexAdjunction
import MumfordUpstream.ComplexSpanningInvariance
import OAI.AlgebraicGeometry.ComplexMultiplication.ProjectiveRationalFilteredClasses
import OAI.Analysis.HodgeTheory.Decomposition.Constructions
import Mathlib.Algebra.DirectSum.Decomposition

/-! Hodge orthogonality on the middle-degree Gysin image of a fibre. -/

namespace Mumford.Betti

open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ProjectiveRationalFilteredClasses
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleOrthogonality.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup.CM.Construction
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Constructions
open scoped BigOperators TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 3600000

private abbrev cup (X : Variety) (p q : ℕ) :=
  singularCohomologyCup (R := ℂ) (TopCat.of X.analyticSpace) p q

private theorem hodgePiece_sum (X : Variety) (n : ℕ) (x : X.complexCohomology n) :
    ∃ a : Bidegree n → X.complexCohomology n,
      (∀ i, a i ∈ hodgePiece X.presentation n i) ∧ (∑ i, a i) = x := by
  classical
  let H := hodgePiece X.presentation n
  let : DirectSum.Decomposition H := (hodge_decomposition_and_filtration X.presentation n).1.chooseDecomposition
  let b := DirectSum.decompose H x
  refine ⟨fun i => (b i).val, fun i => (b i).property, ?_⟩
  rw [← DirectSum.sum_support_decompose H x]
  symm
  exact Finset.sum_subset (Finset.subset_univ b.support) (fun i _ hi => by
    rw [DFinsupp.notMem_support_iff.mp hi]
    rfl)

private theorem typedSummand_eq_zero {ι : Type*} [Fintype ι] (X : Variety) (n : ℕ)
    (tag : ι → Bidegree n) (hTag : Function.Injective tag)
    (a : ι → X.complexCohomology n) (ha : ∀ i, a i ∈ hodgePiece X.presentation n (tag i))
    (hs : (∑ i, a i) = 0) (i : ι) : a i = 0 := by
  classical
  let H := hodgePiece X.presentation n
  let : DirectSum.Decomposition H := (hodge_decomposition_and_filtration X.presentation n).1.chooseDecomposition
  let P := (H (tag i)).subtype.comp
    ((DirectSum.component ℂ (Bidegree n) (fun j => ↥(H j)) (tag i)).comp
      (DirectSum.decomposeLinearEquiv H).toLinearMap)
  have hP : P (∑ j, a j) = a i := by
    rw [map_sum, Finset.sum_eq_single i]
    · change ((DirectSum.decompose H (a i) (tag i)) : X.complexCohomology n) = a i
      exact DirectSum.decompose_of_mem_same H (ha i)
    · intro j _ hj
      change ((DirectSum.decompose H (a j) (tag i)) : X.complexCohomology n) = 0
      exact DirectSum.decompose_of_mem_ne H (ha j) (fun he => hj (hTag he))
    · simp
  rw [hs, map_zero] at hP
  exact hP.symm

private theorem pullback_hodgePiece {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (n : ℕ) (i : Bidegree n) (a : Y.complexCohomology n)
    (ha : a ∈ hodgePiece Y.presentation n i) :
    X.complexBettiPullback f n a ∈ hodgePiece X.presentation n i := by
  rcases i with ⟨⟨p, q⟩, hpq⟩
  change p + q = n at hpq
  subst n
  change a ∈ Y.presentation.pureBettiSubspace p q at ha
  change X.complexBettiPullback f (p + q) a ∈ X.presentation.pureBettiSubspace p q
  rw [IntegralPieces.CM.Abelian.integralPresentation_pureBettiSubspace] at ha ⊢
  exact X.complexBettiPullback_mem_pureBettiSubspace f p q ha

private def raised {n : ℕ} (i : Bidegree n) : Bidegree (n + 2) :=
  ⟨(i.val.1 + 1, i.val.2 + 1), by have h := i.property; omega⟩

private theorem raised_injective (n : ℕ) : Function.Injective (@raised n) := by
  intro i j h
  apply Subtype.ext
  apply Prod.ext
  · exact Nat.add_right_cancel (congrArg (fun k : Bidegree (n + 2) => k.val.1) h)
  · exact Nat.add_right_cancel (congrArg (fun k : Bidegree (n + 2) => k.val.2) h)

private theorem cup_hodgePiece_11 (X : Variety) (n : ℕ) (i : Bidegree n)
    (a : X.complexCohomology n) (c : X.complexCohomology 2)
    (ha : a ∈ hodgePiece X.presentation n i) (hc : c ∈ X.pureBettiSubspace 1 1) :
    cup X n 2 a c ∈ hodgePiece X.presentation (n + 2) (raised i) := by
  rcases i with ⟨⟨p, q⟩, hpq⟩
  change p + q = n at hpq
  subst n
  change a ∈ X.presentation.pureBettiSubspace p q at ha
  rw [IntegralPieces.CM.Abelian.integralPresentation_pureBettiSubspace] at ha
  exact (hodgePiece_mem_iff_native X ((p + q) + 2) (raised ⟨(p, q), rfl⟩) _).mpr
    (projectiveCup_mem_pure X p q 1 1 a c ha hc)

private theorem complexification_tmul (X : Variety) (n : ℕ) (c : ℂ) (a : X.rationalCohomology n) :
    bettiComplexificationEquiv X n (c ⊗ₜ[ℚ] a) = c • X.rationalCohomologyInclusion n a := by
  change singularCohomologyComplexification (schemePointSpace X.toOver) n (c ⊗ₜ[ℚ] a) = _
  rw [singularCohomologyComplexification_tmul]
  rfl

private theorem pullback_conjugate_five {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (z : Y.complexCohomology 5) :
    X.complexBettiPullback f 5 (bettiConjugation Y.presentation 5 z) =
      bettiConjugation X.presentation 5 (X.complexBettiPullback f 5 z) := by
  obtain ⟨v, rfl⟩ := (bettiComplexificationEquiv Y 5).surjective z
  induction v using TensorProduct.inductionOn with
  | tmul c u =>
    rw [complexification_tmul, map_smulₛₗ, map_smul, map_smul, map_smulₛₗ]
    have h1 : bettiConjugation Y.presentation 5 (Y.rationalCohomologyInclusion 5 u) =
        Y.rationalCohomologyInclusion 5 u :=
      projectiveBettiConjugation_rational_positive Y.presentation 4 u
    have h2 := ConcreteCategory.congr_hom (X.rationalCohomologyInclusion_pullback f 5) u
    change X.rationalCohomologyInclusion 5 (pullback f 5 u) =
      X.complexBettiPullback f 5 (Y.rationalCohomologyInclusion 5 u) at h2
    rw [h1, ← h2]
    exact congrArg (fun x : X.complexCohomology 5 => (starRingEnd ℂ) c • x)
      (projectiveBettiConjugation_rational_positive X.presentation 4 (pullback f 5 u)).symm
  | add a b ha hb =>
    simp only [map_add] at *
    rw [ha, hb]

private theorem projectivePairing_zero_unless_complementary (X : Variety)
    (hX : X.complexDimension = 5) (i j : Bidegree 5) (h : i ≠ j)
    (a b : X.complexCohomology 5)
    (ha : a ∈ hodgePiece X.presentation 5 i) (hb : b ∈ hodgePiece X.presentation 5 j) :
    projectiveComplexPairing X 5 5 (by omega) a (bettiConjugation X.presentation 5 b) = 0 := by
  have hb' := (bettiConjugation_mem_iff X.presentation 5 j b).mp hb
  rcases i with ⟨⟨p, q⟩, hpq⟩
  rcases j with ⟨⟨r, s⟩, hrs⟩
  change p + q = 5 at hpq
  change r + s = 5 at hrs
  let a' := cast (congrArg (fun n => (X.complexCohomology n : Type)) hpq.symm) a
  let b' := cast (congrArg (fun n => (X.complexCohomology n : Type)) (by omega : 5 = s + r))
    (bettiConjugation X.presentation 5 b)
  have hpa : a' ∈ X.pureBettiSubspace p q :=
    (hodgePiece_mem_iff_native X 5 ⟨(p, q), hpq⟩ a).mp ha
  have hpb : b' ∈ X.pureBettiSubspace s r :=
    (hodgePiece_mem_iff_native X 5 (swapBidegree ⟨(r, s), hrs⟩) _).mp hb'
  have hNe : p + s ≠ q + r := by
    intro he
    apply h
    apply Subtype.ext
    apply Prod.ext
    · change p = r
      omega
    · change q = s
      omega
  have hzero := projectivePairing_zero_of_pure X p q s r (by omega) hNe a' b' hpa hpb
  have hleft := projectivePairing_cast_left X (s + r) hpq.symm (by omega) (by omega) a b'
  have hright := projectivePairing_cast_right X 5 (by omega : 5 = s + r) (by omega) (by omega)
    a (bettiConjugation X.presentation 5 b)
  exact hright.symm.trans (hleft.symm.trans hzero)

/-- The piece of the Hodge–Riemann relations needed in dimension five:
a class of a single Hodge type in the primitive middle is detected by
its pairing with its own complex conjugate. -/
def PrimitiveMiddleHodgeRiemannFive (X : Variety) (hX : X.complexDimension = 5)
    (c : X.rationalCohomology 2) : Prop :=
  ∀ (i : Bidegree 5) (z : X.complexCohomology 5),
    z ∈ hodgePiece X.presentation 5 i →
    cup X 5 2 z (X.rationalCohomologyInclusion 2 c) = 0 →
    projectiveComplexPairing X 5 5 (by omega) z (bettiConjugation X.presentation 5 z) = 0 →
    z = 0

/-- The primitive middle of the Gysin image vanishes if the fibre
self-intersection does and the primitive Hodge–Riemann pairing detects
each pure component. -/
theorem pushforward_three_eq_zero_of_primitive_of_fibreSelfIntersection {X F : Variety}
    (hX : X.complexDimension = 5) (hF : F.complexDimension = 4)
    (j : F.toOver ⟶ X.toOver) (c : X.rationalCohomology 2)
    (hc : X.rationalCohomologyInclusion 2 c ∈ X.pureBettiSubspace 1 1)
    (hR : PrimitiveMiddleHodgeRiemannFive X hX c)
    (b : F.rationalCohomology 3)
    (hSelf : pullback j 5 (pushforward j 3 5 5 (by omega) (by omega) b) = 0)
    (hPrimitive : singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) 5 2
      (pushforward j 3 5 5 (by omega) (by omega) b) c = 0) :
    pushforward j 3 5 5 (by omega) (by omega) b = 0 := by
  classical
  let z := pushforward j 3 5 5 (by omega) (by omega) b
  let zC : X.complexCohomology 5 := X.rationalCohomologyInclusion 5 z
  let cC : X.complexCohomology 2 := X.rationalCohomologyInclusion 2 c
  obtain ⟨a, ha, hs⟩ := hodgePiece_sum X 5 zC
  have hPull : F.complexBettiPullback j 5 zC = 0 := by
    have h := (ConcreteCategory.congr_hom (F.rationalCohomologyInclusion_pullback j 5) z).symm
    change F.complexBettiPullback j 5 zC = F.rationalCohomologyInclusion 5 (pullback j 5 z) at h
    have hzero : F.rationalCohomologyInclusion 5 (pullback j 5 z) = (0 : F.complexCohomology 5) := by
      rw [show pullback j 5 z = 0 from hSelf]
      exact map_zero (F.rationalCohomologyInclusion 5).hom
    exact h.trans hzero
  have hCup : cup X 5 2 zC cC = 0 := by
    have h := rationalToComplexCohomology_cup (TopCat.of X.analyticSpace) 5 2 z c
    change X.rationalCohomologyInclusion 7
      (singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) 5 2 z c) = cup X 5 2 zC cC at h
    exact h.symm.trans (by rw [hPrimitive, map_zero])
  have hPullA (i : Bidegree 5) : F.complexBettiPullback j 5 (a i) = 0 := by
    apply typedSummand_eq_zero F 5 id Function.injective_id _
      (fun i => pullback_hodgePiece j 5 i (a i) (ha i)) _ i
    rw [← map_sum, hs]
    exact hPull
  have hCupA (i : Bidegree 5) : cup X 5 2 (a i) cC = 0 := by
    let L := (cup X 5 2).flip cC
    have hSum : (∑ i, L (a i)) = 0 := by
      rw [← map_sum, hs]
      exact hCup
    exact typedSummand_eq_zero X 7 raised (raised_injective 5) (fun j => L (a j))
      (fun j => cup_hodgePiece_11 X 5 j (a j) cC (ha j) hc) hSum i
  have hA0 (i : Bidegree 5) : a i = 0 := by
    apply hR i (a i) (ha i) (hCupA i)
    have hPair : projectiveComplexPairing X 5 5 (by omega) zC
        (bettiConjugation X.presentation 5 (a i)) = 0 := by
      rw [projectiveComplexPairing_rationalPushforward j 3 5 5 (by omega) (by omega),
        pullback_conjugate_five, hPullA i, map_zero, map_zero]
    rw [← hs, map_sum, LinearMap.sum_apply] at hPair
    rwa [Finset.sum_eq_single i
      (fun k _ hk => projectivePairing_zero_unless_complementary X hX k i hk (a k) (a i) (ha k) (ha i))
      (by simp)] at hPair
  have hzC : zC = 0 := by rw [← hs]; exact Finset.sum_eq_zero (fun i _ => hA0 i)
  have hT : (1 : ℂ) ⊗ₜ[ℚ] z = 0 := by
    apply (bettiComplexificationEquiv X 5).injective
    rw [complexification_tmul, one_smul, map_zero]
    exact hzC
  exact (MumfordUpstream.ComplexSpanningInvariance.one_tmul_eq_zero_iff z).mp hT

#print axioms pushforward_three_eq_zero_of_primitive_of_fibreSelfIntersection

end
end Mumford.Betti
