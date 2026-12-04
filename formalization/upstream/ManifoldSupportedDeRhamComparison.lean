import MumfordUpstream.ManifoldOpenIntegrationComparison
import MumfordUpstream.RelativeOpenSupportedDerived

/-! The actual supported de Rham comparison on a second-countable
smooth manifold, with the native singular sheaf support. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory Opposite TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Algebra.Homology.MappingConeQuasiIso.CochainComplex.mappingCone
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

private abbrev C := ModuleCat.{0} ℂ
private abbrev coeff := ModuleCat.of ℂ ℂ
private abbrev extend := ComplexShape.embeddingUpNat.extendFunctor C

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine presheaf of de Rham restriction cones. -/
def manifoldDeRhamConePresheaf (O : Opens M) :=
  openPairConePresheaf (X := TopCat.of M) (OpenDeRham.openManifoldDeRhamPresheaf E M) O

/-- Integration sends these cones to smooth singular cones. -/
def manifoldIntegratePresheaf (O : Opens M) :
    manifoldDeRhamConePresheaf E M O ⟶
      openPairConePresheaf (X := TopCat.of M)
        (ManifoldSmoothPresheaf.manifoldSmoothCochainPresheaf E M coeff) O :=
  openPairConeMap (X := TopCat.of M) (ManifoldOpenIntegration.manifoldOpenIntegrationNat E M) O

/-- Restriction from continuous to smooth singular simplices on the
actual support cones. -/
def manifoldRestrictToSmoothPresheaf (O : Opens M) :=
  openPairConeMap (X := TopCat.of M)
    (ManifoldSmoothPresheaf.manifoldSmoothRestrictionNatTrans E M coeff) O

private theorem extend_quasiIso {K L : CochainComplex C ℕ} (f : K ⟶ L)
    (h : QuasiIso f) : QuasiIso (extend.map f) :=
  (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr h

variable [FiniteDimensional ℝ E]

theorem manifoldRestrictToSmoothPresheaf_app_quasiIso (U O : Opens M) :
    QuasiIso ((manifoldRestrictToSmoothPresheaf E M O).app (op U)) := by
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  let : QuasiIso (extend.map (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff ↥U)) :=
    extend_quasiIso _ (GlobalSmoothComparison.quasiIso_manifoldSmoothCochainRestriction E ↥U)
  let : QuasiIso (extend.map (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff ↥(U ⊓ O))) :=
    extend_quasiIso _ (GlobalSmoothComparison.quasiIso_manifoldSmoothCochainRestriction E ↥(U ⊓ O))
  let i := homOfLE (inf_le_left : U ⊓ O ≤ U)
  let P := (Opens.toTopCat (TopCat.of M)).op ⋙ Functor.singularCochainsFunctor coeff
  let Q := ManifoldSmoothPresheaf.manifoldSmoothCochainPresheaf E M coeff
  let a := ManifoldSmoothPresheaf.manifoldSmoothRestrictionNatTrans E M coeff
  have h : extend.map (P.map i.op) ≫ extend.map (a.app (op (U ⊓ O))) =
      extend.map (a.app (op U)) ≫ extend.map (Q.map i.op) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f => extend.map f) (a.naturality i.op)
  exact map_quasiIso_of_vertical_quasiIso _ _
    (extend.map (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff ↥U))
    (extend.map (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff ↥(U ⊓ O))) h

variable [T2Space M] [SecondCountableTopology M]

theorem manifoldIntegratePresheaf_app_quasiIso (U O : Opens M) :
    QuasiIso ((manifoldIntegratePresheaf E M O).app (op U)) := by
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  let : QuasiIso (extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E U)) :=
    extend_quasiIso _ (manifoldOpenIntegration_quasiIso_open E M U)
  let : QuasiIso (extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E (U ⊓ O))) :=
    extend_quasiIso _ (manifoldOpenIntegration_quasiIso_open E M (U ⊓ O))
  have h : extend.map (OpenDeRham.openManifoldDeRhamRestrict E (inf_le_left : U ⊓ O ≤ U)) ≫
      extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E (U ⊓ O)) =
    extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E U) ≫
      extend.map (ManifoldSmoothPresheaf.manifoldSmoothOpenRestriction E M coeff
        (homOfLE (inf_le_left : U ⊓ O ≤ U))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f => extend.map f)
      (ManifoldOpenIntegration.manifoldOpenIntegration_restrict E (M := M)
        (inf_le_left : U ⊓ O ≤ U))
  exact map_quasiIso_of_vertical_quasiIso _ _
    (extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E U))
    (extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E (U ⊓ O))) h

local instance ambientHasDerived : HasDerivedCategory ((TopCat.of M).Sheaf C) :=
  HasDerivedCategory.standard _

/-- The supported de Rham cone is compared to the actual supported
singular sheaf, including all restrictions of the ambient manifold. -/
def manifoldSupportedDerivedDeRhamBettiIso (O : Opens M) :
    DerivedCategory.Q.obj (sheafModel (manifoldDeRhamConePresheaf E M O)) ≅
    DerivedCategory.Q.obj (sheafModel (supportedShiftedPresheafOn (X := TopCat.of M) O)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : MetrizableSpace M := _root_.Manifold.metrizableSpace 𝓘(ℝ,E) M
  exact sheafModelDerivedIso (manifoldIntegratePresheaf E M O)
      (fun U => manifoldIntegratePresheaf_app_quasiIso E M (unop U) O) ≪≫
    (sheafModelDerivedIso (manifoldRestrictToSmoothPresheaf E M O)
      (fun U => manifoldRestrictToSmoothPresheaf_app_quasiIso E M (unop U) O)).symm ≪≫
    (sheafModelDerivedIso (relativeToSingularConeOn (X := TopCat.of M) O)
      (fun U => relativeToSingularConeOn_quasiIso (X := TopCat.of M) (unop U) O)).symm ≪≫
    sheafModelDerivedIso (relativeToSupportedSectionsOn (X := TopCat.of M) O)
      (fun U => relativeToSupportedSectionsOn_quasiIso (X := TopCat.of M) (unop U) O)

#print axioms manifoldSupportedDerivedDeRhamBettiIso

end
end MumfordUpstream.RelativeOpenDeRhamCone
