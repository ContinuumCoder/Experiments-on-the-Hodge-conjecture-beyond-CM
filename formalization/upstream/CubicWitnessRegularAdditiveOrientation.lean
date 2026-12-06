import MumfordUpstream.CubicWitnessRegularLocalizationOrientation
import MumfordUpstream.RegularOrientationAdditiveComparison
import MumfordUpstream.CubicWitnessRegularComplexThomGerms
import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution

/-! The unshifted orientation on the actual regular Gaussian witness pair
is the additive map underlying the complex-vector-space construction. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Opposite
open CubicAmbientSeparation
open MumfordUpstream.ComplexRegularSupportLine MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev Z := schemeComplexPointsFunctor.obj D
private abbrev f : Z ⟶ T := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev U := witnessRegularLocalizationOpen
private abbrev C := ModuleCat.{0} ℂ
private abbrev A := T.Sheaf AddCommGrpCat.{0}
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev L := (sheafForget T).obj ((TopCat.Sheaf.pushforward C f).obj (fieldConstantSheaf ℂ Z))

open CubicAlgebraicAmbient in
local instance witnessAdditiveAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance witnessAdditiveAmbientNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D.left)
local instance witnessAdditiveRegularIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance witnessAdditiveAmbientMetrizable : MetrizableSpace T := by
  let : MetrizableSpace CubicAmbientTopology.CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessAdditiveAmbientLocallyContractible : StronglyLocallyContractibleSpace T :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace
    (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y)
local instance : HasDerivedCategory A := HasDerivedCategory.standard _
local instance : HasDerivedCategory (T.Sheaf C) := HasDerivedCategory.standard _

private theorem f_closed : IsClosedEmbedding f :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion

private abbrev P := relativeCohomologyPresheaf k T (U : Set T) 2

variable (θ : P.obj (op ⊤))
  (hθ : ∀ y : Z, P.germ ⊤ (f y) (by trivial) θ ≠ 0)

/-- Normal orientation of the original regular divisor in the literal
unshifted ordinary relative support object. -/
def witnessRegularAdditiveUnshiftedOrientation :
    (DerivedCategory.Plus.singleFunctor A 2).obj L ≅
      (DerivedCategory.Plus.Q (C := A)).obj (relativeSupportComplex T U) :=
  regularComplexAdditiveUnshiftedOrientation f f_closed U rfl exists_witnessRegularNormalPair θ hθ

set_option linter.defProp false in
def witnessRegularAdditiveUnshiftedOrientation_global (n : ℤ) :=
  regularComplexAdditiveUnshiftedOrientation_global f f_closed U rfl exists_witnessRegularNormalPair θ hθ n

/-- The same orientation written with actual locally constant sections
as the coefficient sheaf on the divisor. -/
def witnessRegularLocallyConstantUnshiftedOrientation :
    (DerivedCategory.Plus.singleFunctor A 2).obj
      ((sheafForget T).obj ((TopCat.Sheaf.pushforward C f).obj
        (OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf Z))) ≅
      (DerivedCategory.Plus.Q (C := A)).obj (relativeSupportComplex T U) :=
  (DerivedCategory.Plus.singleFunctor A 2).mapIso
      (((TopCat.Sheaf.pushforward C f) ⋙ sheafForget T).mapIso
        (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn Z).symm) ≪≫
    witnessRegularAdditiveUnshiftedOrientation θ hθ

/-- The literal complexification of the rational Thom class, before
multiplication by the logarithmic meridian period. -/
abbrev witnessRegularComplexThomAdditiveOrientation :=
  witnessRegularAdditiveUnshiftedOrientation witnessRegularComplexThomTopSection
    witnessRegularComplexThomTopSection_nonzero_germ

abbrev witnessRegularComplexThomLocallyConstantOrientation :=
  witnessRegularLocallyConstantUnshiftedOrientation witnessRegularComplexThomTopSection
    witnessRegularComplexThomTopSection_nonzero_germ

set_option linter.defProp false in
def witnessRegularComplexThomAdditiveOrientation_global (n : ℤ) :=
  witnessRegularAdditiveUnshiftedOrientation_global witnessRegularComplexThomTopSection
    witnessRegularComplexThomTopSection_nonzero_germ n

#print axioms witnessRegularComplexThomAdditiveOrientation
#print axioms witnessRegularComplexThomLocallyConstantOrientation
#print axioms witnessRegularComplexThomAdditiveOrientation_global
#print axioms witnessRegularLocallyConstantUnshiftedOrientation
#print axioms witnessRegularAdditiveUnshiftedOrientation
#print axioms witnessRegularAdditiveUnshiftedOrientation_global

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
