import MumfordUpstream.CanonicalCurveKernel
import MumfordUpstream.MumfordAuxiliaryKernelOnSubspace

/-! # The canonical curve kernel on the actual auxiliary product -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Connected.CM.Construction
open WeightOne.CM CohomologyBaseChange.CM Mumford.AbelianProducts Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev coefficients (X : Variety) (n : ℕ) :=
  singularCohomologyComplexification (Betti.Scheme.schemePointSpace X.toOver) n

/-- A detecting family of actual curves gives the algebraic auxiliary
kernel once the subspace has its geometric `(3,2)` Hodge type. -/
theorem exists_canonical_auxiliary_kernel_on_normalized_subspace
    {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X : Variety}
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (A B E : AbelianVariety) (hA : A.variety.complexDimension = 4)
    (hB : B.variety.complexDimension = 6) (hE : E.variety.complexDimension = 1)
    (D : Fin 5 → Variety) (pr : ∀ i, X.toOver ⟶ (D i).toOver)
    (g : ∀ i, (D i).toOver ⟶ (auxiliaryFactor B E i).toOver)
    (U : Submodule ℚ ((auxiliaryProduct B E).variety.rationalCohomology 5))
    (H : WeightOneHodgeStructure U) (f : U →ₗ[ℚ] A.variety.rationalCohomology 1)
    (hf : IsHodgeMap H (canonicalH1 A.variety) f)
    (hPure : ∀ u ∈ H.holomorphic,
      coefficients (auxiliaryProduct B E).variety 5 (U.subtype.baseChange ℂ u) ∈
        (auxiliaryProduct B E).variety.pureBettiSubspace 3 2)
    (hinj : Function.Injective ((sumTranspose Z).comp
      ((pullback (auxiliaryComparison D pr B E g) 5).comp U.subtype))) :
    ∃ F : Correspondence (auxiliaryProduct B E).variety A.variety 3 1,
      F.codimension = 18 ∧ (F.realizedDegreeFive hA).comp U.subtype = f := by
  let q := auxiliaryComparison D pr B E g
  let i := (pullback q 5).comp U.subtype
  have hA' : 1 + 7 = 2 * A.variety.complexDimension := by omega
  obtain ⟨z,hz⟩ := exists_canonical_kernel_from_detecting_curve_correspondences Z hX H i
    (fun u hu => pullback_subspace_mem_fifth_hodge_type q U u (hPure u hu)) hinj f hf 7 hA'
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
      degreeEquation := by rw [nativeProduct_dim,hP,hA]
      cycle := w }
  refine ⟨F,rfl,?_⟩
  change (rationalGradedCycleAction (nativeProductFst P A.variety) (nativeProductSnd P A.variety)
    18 5 1 7 (by rw [nativeProduct_dim,hP,hA]) hA' w).comp U.subtype = f
  rw [hw,LinearMap.comp_assoc]
  exact hz

#print axioms exists_canonical_auxiliary_kernel_on_normalized_subspace

end

end Mumford.Betti
