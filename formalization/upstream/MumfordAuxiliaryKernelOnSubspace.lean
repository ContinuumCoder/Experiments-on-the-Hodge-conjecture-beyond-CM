import MumfordUpstream.CurveTransposeSupportedKernel
import MumfordUpstream.FivefoldAbelianComparison
import MumfordUpstream.NativeDegreeFiveProduct
import OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Connected

/-! # The actual auxiliary correspondence after transferring support -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Connected.CM.Construction
open WeightOne.CM Mumford.AbelianProducts Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X : Variety}

/-- On the normalized subspace, the actual pullback to the curve
product followed by the transpose support maps is sufficient. A
polarization of the entire fifth cohomology of a resolution is
irrelevant to the construction. -/
theorem exists_auxiliaryKernel_of_transpose_on_normalized_subspace
    [∀ i, PathConnectedSpace (C i).analyticSpace] [PathConnectedSpace X.analyticSpace]
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (K : WeightOneHodgeStructure (CurveCohomology C))
    (Kᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, IsCanonicalH1 (C i) (Kᵢ i))
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ K.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).holomorphic)
    (PU : CM.Polarization.WeightOnePolarization K) (hPU : PU.form = curvePairing Z)
    (A B E : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (hB : B.variety.complexDimension = 6) (hE : E.variety.complexDimension = 1)
    (D : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (D i).toOver)
    (g : ∀ i, (D i).toOver ⟶ (auxiliaryFactor B E i).toOver)
    (U : Submodule ℚ ((auxiliaryProduct B E).variety.rationalCohomology 5))
    (H : WeightOneHodgeStructure U) (f : U →ₗ[ℚ] A.variety.rationalCohomology 1)
    (hf : IsHodgeMap H (canonicalH1 A.variety) f)
    (hδ : IsHodgeMap H K ((sumTranspose Z).comp
      ((pullback (auxiliaryComparison D pr B E g) 5).comp U.subtype)))
    (hδinj : Function.Injective ((sumTranspose Z).comp
      ((pullback (auxiliaryComparison D pr B E g) 5).comp U.subtype))) :
    ∃ F : Correspondence (auxiliaryProduct B E).variety A.variety 3 1,
      F.codimension = 18 ∧ (F.realizedDegreeFive hA).comp U.subtype = f := by
  let : PathConnectedSpace A.variety.analyticSpace := abelian_pathConnected A
  have hA' : 1 + 7 = 2 * A.variety.complexDimension := by omega
  let i := (pullback (auxiliaryComparison D pr B E g) 5).comp U.subtype
  obtain ⟨z,hz⟩ := exists_curveTranspose_kernel_on_subspace Z hX H K (canonicalH1 A.variety) Kᵢ
    hcanonical (by exact ⟨rfl,rfl⟩) hTypes PU hPU i hδ hδinj f hf 7 hA'
  obtain ⟨w,hw⟩ := exists_auxiliaryKernel_precompose D pr B E g hX hB hE 7 hA' z
  let P := (auxiliaryProduct B E).variety
  have hP : P.complexDimension = 20 := auxiliaryProduct_complexDimension B E hB hE
  let F : Correspondence P A.variety 3 1 :=
    { product := nativeProduct P A.variety
      first := nativeProductFst P A.variety
      second := nativeProductSnd P A.variety
      isProduct := nativeProductLimit P A.variety
      proper := projectiveMap_isProper (nativeProductSnd P A.variety)
      codimension := 18
      degreeEquation := by rw [nativeProduct_dim, hP, hA]
      cycle := w }
  refine ⟨F,rfl,?_⟩
  change (rationalGradedCycleAction (nativeProductFst P A.variety) (nativeProductSnd P A.variety)
    18 5 1 7 (by rw [nativeProduct_dim, hP, hA]) hA' w).comp U.subtype = f
  rw [hw, LinearMap.comp_assoc]
  exact hz

#print axioms exists_auxiliaryKernel_of_transpose_on_normalized_subspace

end

end Mumford.Betti
