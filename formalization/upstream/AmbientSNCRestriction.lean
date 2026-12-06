import MumfordUpstream.AmbientSNCDeRhamRestriction
import MumfordUpstream.ClosedSNCCechAugmentation
import MumfordUpstream.GermSupportedBettiKernel
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.IntegrationDerivedClass
import OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

/-! Restriction from the compact ambient de Rham resolution to the
total complex of its actual closed normal-crossing strata. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex₂
open Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantPullbackNormalization
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.Comparison.Betti.SingularExtNaturality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.Analysis.DifferentialForms.Manifold
open MumfordUpstream.ClosedProjectiveDeRhamColumn
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open _root_.AlgebraicTopology.AlternatingCofaceMapComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev c := ComplexShape.up ℕ
private abbrev PT (W : Variety) := schemeComplexPointsFunctor.obj W.toOver

local instance {X : TopCat.{0}} : HasCoproducts.{0} (FormSheaves X) :=
  Mumford.SmallSheafCoproducts.complex X

variable {U : CS} {W : Variety} {j : U ⟶ W.toOver} (D : CompactSNCBoundary W j)
theorem CompactSNCBoundary.ambientDeRhamRestriction_constant :
    LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf W.analyticModel W.analyticSpace ≫
      D.ambientDeRhamRestriction.f 0 =
    Mumford.ClosedConstantExtension.restriction D.closedUnion ≫
      D.closedCechTotalAugmentation.f 0 := by
  change _ ≫ (D.ambientToTerm (.mk 0)).f 0 ≫ D.deRhamBicomplex.ιTotal c 0 0 0 _ = _
  rw [← Category.assoc,D.ambientToZero_constant,D.closedCechTotalAugmentation_zero]
  simp only [Category.assoc]

theorem CompactSNCBoundary.exists_neighborhood_zero_of_closedFormPrimitive (n : ℕ)
    (β : Algebra.SmoothManifoldForm W.analyticModel W.analyticSpace (n+1))
    (hβ : Algebra.SmoothManifoldForm.d β = 0)
    (z : standardConstantSheaf (PT W) ⟶ D.closedFormTotal.X n)
    (hz : ambientFormHom W (n+1) β ≫ D.ambientDeRhamRestriction.f (n+1) =
      z ≫ D.closedFormTotal.d n (n+1)) :
    ∃ O : Opens W.analyticSpace, D.closedUnion ⊆ (O : Set W.analyticSpace) ∧
      RelativeSequence.subspaceCohomologyRestriction (ModuleCat.of ℂ ℂ) (PT W) (O : Set W.analyticSpace)
        (n+1) (Mumford.SmoothFormBettiNeighborhood.bettiClass W.analyticModel W.analyticSpace (n+1) β hβ) = 0 := by
  let : HasDerivedCategory.{1} (ComplexSheaves (TopCat.of W.analyticSpace)) := HasDerivedCategory.standard _
  let : HasExt.{1} (ComplexSheaves (TopCat.of W.analyticSpace)) := HasExt.standard _
  let : QuasiIso D.closedCechTotalAugmentation := D.closedCechTotalAugmentation_quasiIso
  let : MetrizableSpace W.analyticSpace :=
    OAI.AlgebraicGeometry.Comparison.Betti.Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable W
  let : StronglyLocallyContractibleSpace W.analyticSpace :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace W.analyticModel W.analyticSpace
  apply Mumford.GermSupportedBettiKernel.exists_betti_restrict_neighborhood_zero W.analyticModel W.analyticSpace
    D.closedUnion D.closedUnion_isClosed (n+1)
  rw [Mumford.GermSupportedBettiKernel.singularLocallyConstantExtEquiv_bettiClass]
  unfold Mumford.GermSupportedSmoothRepresentative.formExt
  exact Mumford.ClosedCechTotalPrimitive.cocycleExt_comp_eq_zero_of_primitive.{1,0,1}
    (C := ComplexSheaves (TopCat.of W.analyticSpace))
    (Mumford.GermSupportedDeRhamResolution.ambient W.analyticModel W.analyticSpace)
    D.closedCechTotalAugmentation D.ambientDeRhamRestriction
    (Mumford.ClosedConstantExtension.restriction D.closedUnion) D.ambientDeRhamRestriction_constant n
    (ambientFormHom W (n+1) β)
    ((Mumford.GermSupportedSmoothRepresentative.formCocycle_closed_iff W.analyticModel W.analyticSpace
      (n+1) β).2 hβ) z hz

#print axioms CompactSNCBoundary.ambientDeRhamRestriction
#print axioms CompactSNCBoundary.ambientDeRhamRestriction_constant
#print axioms CompactSNCBoundary.exists_neighborhood_zero_of_closedFormPrimitive

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
