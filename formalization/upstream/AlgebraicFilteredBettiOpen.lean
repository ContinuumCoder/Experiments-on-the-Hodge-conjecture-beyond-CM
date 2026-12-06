import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.TruncatedOpenCohomology
import OAI.AlgebraicGeometry.Comparison.Betti.Analytic.CohomologyNaturality
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.FilteredImage

/-! A truncated algebraic de Rham class restricts to the same Betti
class as the corresponding truncation class on an open subscheme. -/

namespace MumfordUpstream.AlgebraicFilteredBettiOpen

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
  (f : X ⟶ Y) [IsOpenImmersion f.left] [IsIntegral X.left] [IsIntegral Y.left]
  [Smooth X.hom] [Smooth Y.hom]
  [MetrizableSpace (schemeComplexPoints X)] [MetrizableSpace (schemeComplexPoints Y)]

def restrictedTruncation (n : ℕ) (r : ℤ) (a : algebraicTruncatedCohomology Y n r) :
    algebraicTruncatedCohomology X n r :=
  TruncatedOpenCohomology.openAlgebraicTruncatedHypercohomologyEquiv f n r
    (DisjointDerivedHom.inverseImageHypercohomologyMap f.left.base
      (algebraicTruncationComplexInt Y r) (n : ℤ) a)

theorem bettiPullback_truncationClass (n : ℕ) (r : ℤ) (a : algebraicTruncatedCohomology Y n r) :
    Sheaves.bettiPullback f n
      (Map.algebraicDeRhamBettiMap Y n (algebraicTruncationClass Y n r a)) =
    Map.algebraicDeRhamBettiMap X n (algebraicTruncationClass X n r (restrictedTruncation f n r a)) := by
  have h := ConcreteCategory.congr_hom (Analytic.CohomologyNaturality.algebraicDeRhamBettiMap_naturality
    f n) (algebraicTruncationClass Y n r a)
  change Map.algebraicDeRhamBettiMap X n (OpenForms.algebraicDeRhamPullback f n
    (algebraicTruncationClass Y n r a)) = _ at h
  rw [TruncatedOpenCohomology.openAlgebraicTruncationClass_naturality f n r a] at h
  exact h.symm

section Compact

open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective

variable (V : IntegralProjectiveVariety)

local instance : IsIntegral V.toOver.left := V.property
local instance : Smooth V.toOver.hom := V.presentation.smooth
local instance : MetrizableSpace (schemeComplexPoints V.toOver) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable V

/-- A closed form in the compact Hodge filtration restricts to an
algebraic truncated class on a smooth open. Both sides are compared
using the actual singular Betti pullback. -/
theorem exists_algebraicOpenTruncation_of_projectiveFilteredForm
    {U : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (j : U ⟶ V.toOver) [IsOpenImmersion j.left] [IsIntegral U.left] [Smooth U.hom]
    [MetrizableSpace (schemeComplexPoints U)] (n : ℕ) (r : ℤ)
    (α : OAI.Analysis.DifferentialForms.Manifold.ManifoldDeRham.manifoldClosedForms
      V.analyticModel V.analyticSpace n)
    (hα : α.val ∈ ManifoldFormFiltration.Hodge.manifoldFormFiltration V.analyticModel V.analyticSpace n r) :
    ∃ u : algebraicTruncatedCohomology U n r,
      Map.algebraicDeRhamBettiMap U n (algebraicTruncationClass U n r u) =
        Sheaves.bettiPullback j n ((Smooth.ReferenceCongruence.bettiDownEquiv V.toOver n).symm
          ((V.deRhamBettiIso n).hom (V.deRhamClass n α))) := by
  let b := (V.deRhamBettiIso n).hom (V.deRhamClass n α)
  obtain ⟨d,hd,hb⟩ := (Projective.FilteredImage.Integration.projective_algebraicFiltration_image_iff V n r b).mpr
    ⟨α,hα,rfl⟩
  obtain ⟨a,ha⟩ := (filtration66_mem_iff_truncatedClass V.toOver n r d).mp hd
  refine ⟨restrictedTruncation j n r a, (bettiPullback_truncationClass j n r a).symm.trans ?_⟩
  rw [ha]
  apply congrArg (Sheaves.bettiPullback j n)
  let e := Smooth.ReferenceCongruence.bettiDownEquiv V.toOver n
  apply e.injective
  change e (Map.algebraicDeRhamBettiMap V.toOver n d) = e (e.symm b)
  exact hb.trans (e.apply_symm_apply b).symm

end Compact

#print axioms bettiPullback_truncationClass
#print axioms exists_algebraicOpenTruncation_of_projectiveFilteredForm

end
end MumfordUpstream.AlgebraicFilteredBettiOpen
