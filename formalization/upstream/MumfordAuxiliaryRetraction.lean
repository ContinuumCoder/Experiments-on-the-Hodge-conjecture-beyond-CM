import MumfordUpstream.CurveRetractionKernel
import MumfordUpstream.FivefoldAbelianComparison
import OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Connected

/-! # The supported auxiliary comparison to the original abelian fourfold -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Connected.CM.Construction
open WeightOne.CM Mumford.GeometricCorrespondences Mumford.AbelianProducts
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X : Variety}

/-- A supported fivefold realization and the actual five-factor comparison
supply the normalized graded kernel from the auxiliary abelian product to
the original fourfold. The displayed compatibility is on the chosen
normalized-cube summand, and the conclusion uses the same scalar-extended
cycle action as the product pairings. -/
theorem exists_mumford_auxiliary_retraction [∀ i, PathConnectedSpace (C i).analyticSpace]
    [PathConnectedSpace X.analyticSpace]
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (W : Submodule ℚ (X.rationalCohomology 5)) (hW : ∀ a, sumForward Z a ∈ W)
    (hgen : Function.Surjective ((sumForward Z).codRestrict W hW))
    (H : WeightOneHodgeStructure W) (J : WeightOneHodgeStructure (CurveCohomology C))
    (Jᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, IsCanonicalH1 (C i) (Jᵢ i))
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ J.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Jᵢ i).holomorphic)
    (PW : CM.Polarization.WeightOnePolarization H) (PU : CM.Polarization.WeightOnePolarization J)
    (hPW : PW.form = (pairingLinear X 5 5 (by simp [hX])).compl₁₂ W.subtype W.subtype)
    (hPU : PU.form = curvePairing Z)
    (hΓ : IsHodgeMap J H ((sumForward Z).codRestrict W hW))
    (A B E : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (hB : B.variety.complexDimension = 6) (hE : E.variety.complexDimension = 1)
    (V : WeightOneHodgeStructure (A.variety.rationalCohomology 1)) (hV : IsCanonicalH1 A.variety V)
    (u : W →ₗ[ℚ] A.variety.rationalCohomology 1) (hu : IsHodgeMap H V u)
    (D : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (D i).toOver)
    (g : ∀ i, (D i).toOver ⟶ (auxiliaryFactor B E i).toOver)
    (U : Submodule ℚ ((auxiliaryProduct B E).variety.rationalCohomology 5)) (v : U →ₗ[ℚ] W)
    (hv : (pullback (auxiliaryComparison D pr B E g) 5).comp U.subtype = W.subtype.comp v) :
    ∃ Γ : Correspondence (auxiliaryProduct B E).variety A.variety 3 1,
      Γ.codimension = 18 ∧
      ∀ (K : Type*) [Field K] [Algebra ℚ K],
        (Γ.gradedAction K 5 1 7 (by have h := Γ.degreeEquation; omega) (by omega) ((1 : K) ⊗ₜ[ℚ] Γ.cycle)).comp
          (U.subtype.baseChange K) = (u.comp v).baseChange K := by
  let : PathConnectedSpace A.variety.analyticSpace := abelian_pathConnected A
  have hA' : 1 + 7 = 2 * A.variety.complexDimension := by omega
  obtain ⟨z, hz⟩ := exists_supported_weightOne_kernel Z hX W hW hgen H J V Jᵢ hcanonical hV hTypes
    PW PU hPW hPU hΓ u hu 7 hA'
  obtain ⟨w, hw⟩ := exists_auxiliaryKernel_precompose D pr B E g hX hB hE 7 hA' z
  let P := (auxiliaryProduct B E).variety
  have hP : P.complexDimension = 20 := auxiliaryProduct_complexDimension B E hB hE
  let Γ : Correspondence P A.variety 3 1 :=
    { product := nativeProduct P A.variety
      first := nativeProductFst P A.variety
      second := nativeProductSnd P A.variety
      isProduct := nativeProductLimit P A.variety
      proper := projectiveMap_isProper (nativeProductSnd P A.variety)
      codimension := 18
      degreeEquation := by rw [nativeProduct_dim, hP, hA]
      cycle := w }
  have hΓ' : ((Γ.codimension + Γ.codimension) + 5) + 7 = 2 * Γ.product.complexDimension := by
    have h := Γ.degreeEquation
    omega
  refine ⟨Γ, rfl, ?_⟩
  intro K _ _
  have ha : Γ.gradedAction K 5 1 7 hΓ' hA' ((1 : K) ⊗ₜ[ℚ] Γ.cycle) =
      (rationalGradedCycleAction Γ.first Γ.second Γ.codimension 5 1 7 hΓ' hA' Γ.cycle).baseChange K :=
    gradedCycleAction_of_rational K _ _ _ _ _ _ _ _ _
  rw [ha, ← LinearMap.baseChange_comp]
  apply congrArg (LinearMap.baseChange K)
  change (rationalGradedCycleAction (nativeProductFst P A.variety) (nativeProductSnd P A.variety) 18 5 1 7
    hΓ' hA' w).comp U.subtype = u.comp v
  rw [hw, LinearMap.comp_assoc, hv, ← LinearMap.comp_assoc, hz]

#print axioms exists_mumford_auxiliary_retraction

end

end Mumford.Betti
