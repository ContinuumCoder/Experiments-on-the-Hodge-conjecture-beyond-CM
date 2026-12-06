import MumfordUpstream.CubicWitnessResidueLocallyConstantReadout
import MumfordUpstream.CubicWitnessRegularLocallyConstantOrientationBetti
import MumfordUpstream.ClosedSingleBettiShift

/-! The native residue readout and the literal complex Thom comparison
use the same shifted Betti normalization on the regular divisor. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open MumfordUpstream.ClosedGlobalTopNaturality MumfordUpstream.ClosedLocallyConstantBettiReadout
open MumfordUpstream.AdditiveClosedSingleReadout MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev UC : C ⥤ Ab := forget₂ _ _
private abbrev D := witnessOriginalRegularOver
private abbrev V := schemeComplexPointsFunctor.obj D
private abbrev W := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev i : V ⟶ W := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev hi : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion
private abbrev L := (TopCat.Sheaf.pushforward Ab i).obj ((sheafForget V).obj (locallyConstantSheaf V))
local instance residueThomClosedContractible : StronglyLocallyContractibleSpace V :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel D) (schemeComplexPoints D)
local instance residueThomClosedPath : LocallyPathConnectedSpace V :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel D) (schemeComplexPoints D)
local instance residueThomClosedMetric : MetrizableSpace V := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
private abbrev A := W.Sheaf Ab
local instance residueThomSheafDerived : HasDerivedCategory A := HasDerivedCategory.standard _
local instance residueThomGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
private abbrev Γ := Sheaf.Γ (Opens.grothendieckTopology W) Ab
local instance residueThomSectionsAdditive : Γ.Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology W) Ab).right_adjoint_additive
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 5
private abbrev B := Γ.rightDerivedFunctorPlus ⋙ H
private abbrev Z := (DerivedCategory.Plus.singleFunctor A 1).obj L
private abbrev jt := UC.map (homologyMap (Functor.singularPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso V).hom) 4)

theorem witnessRegularClosedBetti_eq_shiftedThom :
    closedComplexLocallyConstantBetti i hi 1 4 = witnessRegularShiftedClosedThomBetti :=
  closedComplexLocallyConstantBetti_step i hi

theorem witnessRegularSignedClosedResidueIso_ThomReadout :
    B.map witnessRegularSignedClosedResidueIso.hom ≫
      H.map ((derivedGlobalTopIso W).hom.app Z) ≫ witnessRegularShiftedClosedThomBetti.inv =
    witnessNativeRegularClosedBetti ≫ jt := by
  rw [← witnessRegularClosedBetti_eq_shiftedThom]
  exact witnessRegularSignedClosedResidueIso_readout

#print axioms witnessRegularSignedClosedResidueIso_ThomReadout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
