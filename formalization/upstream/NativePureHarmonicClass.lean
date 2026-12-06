import MumfordUpstream.ProjectiveNativeHarmonicPurity
import MumfordUpstream.PrimitiveFibreGysin

/-! The native pure harmonic representative and Betti conjugation. -/

namespace Mumford.Betti

open CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.Conjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveBettiConjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.ProjectiveRationalFilteredClasses
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicTopology.Kunneth.ProjectiveCupPurity.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.ClassRepresentatives
open OAI.Analysis.DifferentialForms.Manifold.CovectorAction
open OAI.Analysis.DifferentialForms.Manifold.ManifoldBidegree
open OAI.Analysis.DifferentialForms.Manifold.ManifoldDeRham
open OAI.Analysis.HodgeTheory.Decomposition.AdjointAlgebra.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SmoothHarmonic.Constructions
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4300
set_option maxHeartbeats 2500000

theorem projectiveBettiConjugation_eq_native (X : Variety) (n : ℕ) (z : X.complexCohomology (n+1)) :
    bettiConjugation X.presentation (n+1) z = conjugateBettiHSucc X n z := by
  let e := OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction.bettiComplexificationEquiv X (n+1)
  obtain ⟨t,rfl⟩ := e.surjective z
  induction t using TensorProduct.inductionOn with
  | tmul c u =>
    have hcu : e (c ⊗ₜ[ℚ] u) = c • X.rationalCohomologyInclusion (n+1) u := by
      change singularCohomologyComplexification _ (n+1) (c ⊗ₜ[ℚ] u) = _
      rw [singularCohomologyComplexification_tmul]
      rfl
    have hf : bettiConjugation X.presentation (n+1) (X.rationalCohomologyInclusion (n+1) u) =
        X.rationalCohomologyInclusion (n+1) u :=
      projectiveBettiConjugation_rational_positive X.presentation n u
    rw [hcu, map_smulₛₗ, map_smulₛₗ, hf]
    have hu : conjugateBettiHSucc X n (X.rationalCohomologyInclusion (n+1) u) =
        X.rationalCohomologyInclusion (n+1) u :=
      conjugateSimplicialHSucc_rational (OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace X.toOver) n u
    rw [hu]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem projectiveFormBettiClass_conjugate (X : Variety) (n : ℕ)
    (a : manifoldClosedForms X.analyticModel X.analyticSpace (n+1)) :
    projectiveFormBettiClass X (n+1) (conjugateClosedForm a) =
      bettiConjugation X.presentation (n+1) (projectiveFormBettiClass X (n+1) a) := by
  rw [projectiveBettiConjugation_eq_native]
  exact (conjugateBettiHSucc_formClass X n a).symm

theorem exists_projective_pure_harmonic_representative (X : Variety) (n : ℕ)
    [MeasurableSpace X.analyticSpace] [BorelSpace X.analyticSpace] (i : Bidegree (n+1))
    (z : X.complexCohomology (n+1)) (hz : z ∈ hodgePiece X.presentation (n+1) i) :
    ∃ a : ProjectiveSmoothHarmonics X n, a.val ∈ projectivePureForms X (n+1) i ∧
      projectiveFormBettiClass X (n+1) (projectiveHarmonicToClosed X n a) = z := by
  have nativePureRepresentative (m : ℕ) (j : Bidegree m) (v : X.complexCohomology m)
      (hv : v ∈ hodgePiece X.presentation m j) :
      ∃ t : manifoldClosedForms X.analyticModel X.analyticSpace m,
        t.val ∈ projectivePureForms X m j ∧ projectiveFormBettiClass X m t = v := by
    rcases j with ⟨⟨p,q⟩, hpq⟩
    change p+q=m at hpq
    subst m
    have hv' : v ∈ X.pureBettiSubspace p q :=
      (hodgePiece_mem_iff_native X (p+q) ⟨(p,q),rfl⟩ v).mp hv
    obtain ⟨t, ht, he⟩ := (X.mem_pureBettiSubspace_iff p q v).mp hv'
    refine ⟨t, (mem_projectivePureForms_chart X (p+q) ⟨(p,q),rfl⟩ t.val).mpr ?_, he⟩
    exact (hasManifoldBidegree_iff_tangentBidegree t.val.val).mpr ht
  obtain ⟨t, ht, htZ⟩ := nativePureRepresentative (n+1) i z hz
  let a := projectiveSmoothHarmonicPart X n t.val
  let h : ProjectiveSmoothHarmonics X n := ⟨a, (projectivePositiveLaplacian_eq_zero_iff X n a).mpr
    (projectiveSmoothHarmonicPart_closed_coclosed X n t.val)⟩
  refine ⟨h, projectiveSmoothHarmonicPart_pure_native X n i t.val ht, ?_⟩
  rw [← htZ]
  apply congrArg (X.deRhamBettiIso (n+1)).hom
  apply (manifoldDeRhamFormClass_eq_iff X.analyticModel X.analyticSpace (n+1) _ _).mpr
  let γ := projectiveCodifferential X n (projectiveSmoothGreen X n t.val)
  have he : t.val = a + SmoothManifoldForm.d γ :=
    projective_closed_harmonic_representative X n t.val t.property
  have hγ : SmoothManifoldForm.d γ = t.val - a :=
    eq_sub_of_add_eq ((add_comm (SmoothManifoldForm.d γ) a).trans he.symm)
  refine ⟨-γ, ?_⟩
  change SmoothManifoldForm.d (-γ) = a - t.val
  rw [map_neg, hγ, neg_sub]

#print axioms projectiveFormBettiClass_conjugate
#print axioms exists_projective_pure_harmonic_representative

end
end Mumford.Betti
