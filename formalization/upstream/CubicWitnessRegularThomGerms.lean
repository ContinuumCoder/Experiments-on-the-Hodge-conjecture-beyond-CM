import MumfordUpstream.CubicWitnessRegularLocalizationOrientation
import MumfordUpstream.CubicWitnessRegularThom
import OAI.AlgebraicGeometry.CycleClass.Geometric.NormalRestriction

/-! The global Thom class of the actual regular witness pair induces
its positive normal generator on each rational relative stalk. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CubicAmbientTopology CubicAmbientSeparation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion.Constructions
open OAI.AlgebraicGeometry.CycleClass.Thom.Closed.ComplexImmersion.Constructions
open OAI.AlgebraicGeometry.CycleClass.Geometric.NormalRestriction.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCohomologySections.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev X := witnessOriginalRegularOver
private abbrev Y := witnessRegularAmbientOver
private abbrev i := witnessRegularDivisorInclusion
private abbrev A := schemeComplexPointsFunctor.obj X
private abbrev B := schemeComplexPointsFunctor.obj Y
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev V := witnessRegularLocalizationOpen
private abbrev P := relativeCohomologyPresheaf Q B (V : Set B) 2

open CubicAlgebraicAmbient in
local instance thomAmbientSchemeIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance thomRegularAmbientNonempty : Nonempty Y.left := Nonempty.map i.left
  (inferInstance : Nonempty X.left)
local instance thomRegularAmbientIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance thomRegularAmbientMetrizable : MetrizableSpace (schemeComplexPoints Y) := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace

private abbrev Z := schemeClosedImmersion i 1 witnessRegularDivisorDifferential_codimension
private abbrev e := relativeCohomologyPresheafTopIso Q B (V : Set B) 2

def witnessRegularThomTopSection : P.obj (op ⊤) :=
  e.inv Z.regularThomClass

theorem witnessRegularThomTopSection_normalized_germ (y : A) :
    let W := Z.regularFixedNormalPair y
    P.germ ⊤ (schemeComplexPoints.map i y) (by trivial) witnessRegularThomTopSection =
      W.relativeCohomologyGerm 2 W.rationalClassFin := by
  let W := Z.regularFixedNormalPair y
  let g := P.germ W.openNeighborhood (schemeComplexPoints.map i y) W.point_mem_neighborhood
  have h := ConcreteCategory.congr_hom
    (relativeCohomologyOpenRestriction_germ Q B (V : Set B) W.openNeighborhood
      (schemeComplexPoints.map i y) W.point_mem_neighborhood 2) Z.regularThomClass
  have hW : relativeCohomologyOpenRestriction Q B (V : Set B) W.openNeighborhood 2 Z.regularThomClass =
      W.rationalClassFin :=
    (Z.regularThomClass_restrict_normalPair y W (Z.regularFixedNormalPair_ambientChart_mdifferentiable y)).trans
      W.rationalClassFin_eq_normalPullback.symm
  change P.germ ⊤ (schemeComplexPoints.map i y) (by trivial) (e.inv Z.regularThomClass) =
    g W.rationalClassFin
  exact h.symm.trans (congrArg g hW)

theorem witnessRegularThomTopSection_nonzero_germ (y : A) :
    P.germ ⊤ (schemeComplexPoints.map i y) (by trivial) witnessRegularThomTopSection ≠ 0 := by
  let W := Z.regularFixedNormalPair y
  intro hz
  have h := witnessRegularThomTopSection_normalized_germ y
  have hz' : (W.relativeCohomologyGermIso 2).hom W.rationalClassFin =
      (W.relativeCohomologyGermIso 2).hom 0 :=
    (h.symm.trans hz).trans (W.relativeCohomologyGermIso 2).hom.hom.map_zero.symm
  exact W.rationalClassFin_ne_zero ((W.relativeCohomologyGermIso 2).toLinearEquiv.injective hz')

#print axioms witnessRegularThomTopSection_normalized_germ
#print axioms witnessRegularThomTopSection_nonzero_germ

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
