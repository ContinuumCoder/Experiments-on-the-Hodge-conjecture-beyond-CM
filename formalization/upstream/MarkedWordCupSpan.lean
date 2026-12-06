import MumfordUpstream.NativeSlotCoefficientNormalization
import MumfordUpstream.NormalizedCurveWordEvaluation
import MumfordUpstream.ComplexSpanningInvariance

/-! The rational span of the marked words lies in the actual five-factor
cup subspace used in the compact boundary argument. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.Betti Mumford.QuaternionTriple
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

private theorem baseChange_quotient_kills_auxiliaryWords (B R : AbelianVariety)
    {P : Variety} (C : Fin 5 → Variety) (pr : ∀ i, P.toOver ⟶ (C i).toOver)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B R i).toOver)
    (a : P.toOver ⟶ (auxiliaryProduct B R).toOver)
    (ha : ∀ i, a ≫ factorProjection 4 (auxiliaryFactor B R) i = pr i ≫ g i)
    (v : ∀ i, ℂ ⊗[ℚ] (auxiliaryFactor B R i).variety.rationalCohomology 1) :
    let U := Submodule.span ℚ (Set.range (fiveFactorCup C pr))
    ((U.mkQ.comp (pullback a 5)).baseChange ℂ) (nativeH1ProductClass ℂ 4 (auxiliaryFactor B R) v) = 0 := by
  intro U
  let X := (auxiliaryProduct B R).variety
  let q := (U.mkQ.comp (pullback a 5)).baseChange ℂ
  let L := (coefficientOrderedSlotCup ℂ X 5).compLinearMap
    (fun i => (pullback (factorProjection 4 (auxiliaryFactor B R) i) 1).baseChange ℂ)
  have hL (x : ∀ i, ℂ ⊗[ℚ] (auxiliaryFactor B R i).variety.rationalCohomology 1) :
      L x = nativeH1ProductClass ℂ 4 (auxiliaryFactor B R) x :=
    (nativeH1ProductClass_eq_coefficientOrderedSlotCup ℂ 4 (auxiliaryFactor B R) x).symm
  let b (i : Fin 5) := Module.Basis.ofVectorSpace ℚ ((auxiliaryFactor B R i).variety.rationalCohomology 1)
  have hz : q.compMultilinearMap L = 0 := by
    apply Module.Basis.ext_multilinear (fun i => (b i).baseChange ℂ)
    intro v
    let u (i : Fin 5) := b i (v i)
    simp only [LinearMap.compMultilinearMap_apply, zero_apply, Module.Basis.baseChange_apply]
    change q (L (fun i => (1 : ℂ) ⊗ₜ[ℚ] u i)) = 0
    rw [hL, nativeAuxiliaryWord_on_rational, LinearMap.baseChange_tmul]
    change (1 : ℂ) ⊗ₜ[ℚ] (U.mkQ (pullback a 5 (fiveFactorCup _ _ u))) = 0
    rw [fiveFactorCup_pullback C _ pr _ a g ha]
    have hm : fiveFactorCup C pr (fun i => pullback (g i) 1 (u i)) ∈ U :=
      Submodule.subset_span ⟨_,rfl⟩
    have hq : U.mkQ (fiveFactorCup C pr (fun i => pullback (g i) 1 (u i))) = 0 :=
      (Submodule.Quotient.mk_eq_zero U).mpr hm
    rw [hq, TensorProduct.tmul_zero]
  have h := DFunLike.congr_fun hz v
  change q (L v) = 0 at h
  rwa [hL] at h

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- Each individual marked word lies in the complexified span of the
genuine rational five-factor cups. -/
theorem pulledProjectedWord_fiveFactorCupSpan_mkQ_eq_zero
    {ε : TypeHodgeStructure.CMEmbeddingType K} (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (C : Fin 5 → Variety)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (D : Fin 5 → Variety) (pr : ∀ i, (productOfCurves C).toOver ⟶ (D i).toOver)
    (g' : ∀ i, (D i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (h : ∀ i, auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g ≫
      factorProjection 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) i = pr i ≫ g' i)
    (i : Bool × Word) :
    ((Submodule.span ℚ (Set.range (fiveFactorCup D pr))).mkQ.baseChange ℂ)
      (pulledProjectedWord m B R C g τ i) = 0 := by
  classical
  let U := Submodule.span ℚ (Set.range (fiveFactorCup D pr))
  let a := auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g
  let q := U.mkQ.baseChange ℂ
  unfold pulledProjectedWord projectedOrientedWord
  rw [nativeCubeAverage_word_eq_signed_sum]
  change q ((pullback a 5).baseChange ℂ ((6 : ℂ)⁻¹ • _)) = 0
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, map_smul, map_sum]
  have hz := baseChange_quotient_kills_auxiliaryWords B.abelianVariety R.abelianVariety D pr g' a h
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro π _
  rw [map_smul]
  apply smul_eq_zero_of_right
  exact hz _

/-- A rational range whose scalar extension is spanned by the sixteen words
lies in the geometric cup span. The projection and comparison maps may be
presented in different coordinates as long as their component maps agree. -/
theorem markedWordRange_le_fiveFactorCupSpan
    {ε : TypeHodgeStructure.CMEmbeddingType K} (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (C : Fin 5 → Variety)
    (g : ∀ i, (C i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (D : Fin 5 → Variety) (pr : ∀ i, (productOfCurves C).toOver ⟶ (D i).toOver)
    (g' : ∀ i, (D i).toOver ⟶ (auxiliaryFactor B.abelianVariety R.abelianVariety i).toOver)
    (h : ∀ i, auxiliaryComparison C (curveFactorProjection C) B.abelianVariety R.abelianVariety g ≫
      factorProjection 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) i = pr i ≫ g' i)
    {S : Type} [AddCommGroup S] [Module ℚ S]
    (T : S →ₗ[ℚ] (productOfCurves C).rationalCohomology 5)
    (hspan : (T.baseChange ℂ).range = Submodule.span ℂ (Set.range (pulledProjectedWord m B R C g τ))) :
    T.range ≤ Submodule.span ℚ (Set.range (fiveFactorCup D pr)) := by
  classical
  let U := Submodule.span ℚ (Set.range (fiveFactorCup D pr))
  let q := U.mkQ.baseChange ℂ
  have hs : (T.baseChange ℂ).range ≤ q.ker := by
    rw [hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (pulledProjectedWord_fiveFactorCupSpan_mkQ_eq_zero m B R C g τ D pr g' h i)
  rintro _ ⟨x,rfl⟩
  have ht := LinearMap.mem_ker.mp (hs (LinearMap.mem_range_self _ ((1 : ℂ) ⊗ₜ[ℚ] x)))
  change U.mkQ.baseChange ℂ (T.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] x)) = 0 at ht
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at ht
  exact (Submodule.Quotient.mk_eq_zero U).mp
    ((MumfordUpstream.ComplexSpanningInvariance.one_tmul_eq_zero_iff (U.mkQ (T x))).mp ht)

#print axioms pulledProjectedWord_fiveFactorCupSpan_mkQ_eq_zero
#print axioms markedWordRange_le_fiveFactorCupSpan

end
end Mumford.QuaternionHodgeStructure

