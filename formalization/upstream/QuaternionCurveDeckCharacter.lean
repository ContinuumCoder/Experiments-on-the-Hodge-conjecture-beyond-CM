import MumfordUpstream.QuaternionCertifiedCurvePullback
import MumfordUpstream.NativeMarkedAuxiliaryWords
import MumfordUpstream.CyclicPeriodDeckPowerCharacter

/-! The marked sixfold's individual quaternionic coordinates pull back
to their actual compact deck eigenspaces. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module Mumford.Betti Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BilinearRational.CM.Construction
open WeightOne.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
  (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)
  {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra (PrimitiveDeckField b) E] [IsScalarTower ℚ (PrimitiveDeckField b) E]

private abbrev K := PrimitiveDeckField b
private abbrev V := compactPeriodVariety b p hp
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev D := compactPeriodPrimitiveDeck b p hp ζ hζ

omit [IsScalarTower ℚ (PrimitiveDeckField b) E] in
/-- The certified compact comparison retains the deck eigenvalue of
each of the two coordinates at every embedding. -/
theorem markedSixfoldCurvePullback_mem_deckEigenspace
    (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization
      (hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem))
    (f : (V b p hp).toOver ⟶ B.abelianVariety.toOver)
    (e : (E × E) ≃ₗ[K b] (P b p hp ζ hζ).range) (k : ℚ)
    (hPull : ∀ u, pullback f 1 (B.comparison u) = k • (e u).val)
    (σ : Emb E) (i : Fin 2) :
    bettiComplexificationEquiv (V b p hp) 1 ((pullback f 1).baseChange ℂ
      (markedSixfoldEigenvector _ B σ i)) ∈ compactPeriodDeckEigenspace b p hp ζ hζ
        (σ (algebraMap (K b) E (primitiveDeckRoot b))) := by
  classical
  let r := primitiveDeckRoot b
  let w := σ (algebraMap (K b) E r)
  let x := (coordinates E).symm (Pi.single σ (Basis.finTwoProd ℂ i))
  let T := scalarEndomorphism (K b) r (U := E × E)
  let eQ := (e.restrictScalars ℚ).toLinearMap
  let y := eQ.baseChange ℂ x
  have hT : T.baseChange ℂ x = w • x := by
    apply (coordinates E).injective
    have hA : T = scalarEndomorphism E (algebraMap (K b) E r) (U := E × E) := by
      apply LinearMap.ext
      intro v
      exact (IsScalarTower.algebraMap_smul E r v).symm
    rw [hA,map_smul]
    funext τ
    rw [coordinates_scalar,Pi.smul_apply,show coordinates E x = Pi.single σ (Basis.finTwoProd ℂ i)
      from (coordinates E).apply_symm_apply _]
    by_cases h : τ = σ
    · subst τ
      rfl
    · rw [Pi.single_eq_of_ne h,smul_zero,smul_zero]
  have hComm : (D b p hp ζ hζ).comp eQ = eQ.comp T := by
    apply LinearMap.ext
    intro v
    change compactPeriodPrimitiveDeck b p hp ζ hζ (e v) = e (r • v)
    rw [← compactPeriodPrimitiveDeckFieldAction_root]
    exact (e.map_smul r v).symm
  have hY : y ∈ Mumford.weightOneCharacter (D b p hp ζ hζ) w := by
    apply Mumford.mem_weightOneCharacter.mpr
    have h := congrArg (LinearMap.baseChange ℂ) hComm
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h
    have hx := DFunLike.congr_fun h x
    change (D b p hp ζ hζ).baseChange ℂ y = eQ.baseChange ℂ (T.baseChange ℂ x) at hx
    rw [hT,map_smul] at hx
    exact hx
  have hJ := (compactPrimitiveDeck_character_iff b p hp ζ hζ y w).mp hY
  let S := (P b p hp ζ hζ).range.subtype
  have hMap : (pullback f 1).comp B.comparison.toLinearMap = k • S.comp eQ :=
    LinearMap.ext hPull
  have hComplex := congrArg (LinearMap.baseChange ℂ) hMap
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_smul,LinearMap.baseChange_comp] at hComplex
  have h := DFunLike.congr_fun hComplex x
  change (pullback f 1).baseChange ℂ (markedSixfoldEigenvector _ B σ i) =
    k • S.baseChange ℂ y at h
  rw [h,← IsScalarTower.algebraMap_smul ℂ k (S.baseChange ℂ y),map_smul]
  exact (compactPeriodDeckEigenspace b p hp ζ hζ w).smul_mem (algebraMap ℚ ℂ k) hJ

omit [IsScalarTower ℚ (PrimitiveDeckField b) E] in
/-- Powers of the compact deck automorphism act on the actual marked
degree-one pullback by the powers of its specified quadratic character. -/
theorem markedSixfoldCurvePullback_power_character
    (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization
      (hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem))
    (f : (V b p hp).toOver ⟶ B.abelianVariety.toOver)
    (e : (E × E) ≃ₗ[K b] (P b p hp ζ hζ).range) (k : ℚ)
    (hPull : ∀ u, pullback f 1 (B.comparison u) = k • (e u).val)
    (σ : Emb E) (i : Fin 2) (n : ℕ) :
    let d : (V b p hp).toOver ⟶ (V b p hp).toOver :=
      (compactPeriodDeckOver b p hp (ζ ^ n) (by rw [pow_right_comm, hζ, one_pow])).hom
    let v := (pullback f 1).baseChange ℂ (markedSixfoldEigenvector _ B σ i)
    (pullback d 1).baseChange ℂ v = (σ (algebraMap (K b) E (primitiveDeckRoot b))) ^ n • v := by
  intro d v
  let J : Complexification ((V b p hp).rationalCohomology 1) ≃ₗ[ℂ] compactPeriodBettiH1 b p hp :=
    bettiComplexificationEquiv (V b p hp) 1
  let a := σ (algebraMap (K b) E (primitiveDeckRoot b))
  have hMem := markedSixfoldCurvePullback_mem_deckEigenspace b p hp ζ hζ m B f e k hPull σ i
  change (compactPeriodBettiH1Deck b p hp ζ hζ).hom (J v) - a • J v = 0 at hMem
  have hd := compactPeriodBettiH1Deck_pow_character b p hp ζ hζ a (J v) (sub_eq_zero.mp hMem) n
  apply J.injective
  rw [map_smul]
  exact (complexification_pullback (V := V b p hp) (W := V b p hp) d 1 v).trans hd

#print axioms markedSixfoldCurvePullback_mem_deckEigenspace
#print axioms markedSixfoldCurvePullback_power_character

end

end Mumford.QuaternionHodgeStructure
