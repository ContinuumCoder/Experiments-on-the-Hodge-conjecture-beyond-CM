import MumfordUpstream.CubicWitnessRegularNormalPairs
import MumfordUpstream.ComplexRegularLocalizationOrientation
import MumfordUpstream.CubicAmbientIntegral
import OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible

/-! The canonical complex orientation in the ordinary localization
triangle of the original regular witness pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Opposite
open CubicAmbientSeparation
open Mumford.SingleDegreeNormalization
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexRegularSupportLine
open MumfordUpstream.ComplexSingularSupportDerived MumfordUpstream.ComplexLocalizationPurity
open MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev Z := schemeComplexPointsFunctor.obj D
private abbrev f : Z ⟶ T := schemeComplexPointsFunctor.map i
private abbrev C := ModuleCat.{0} ℂ
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev A := T.Sheaf AddCommGrpCat.{0}

open CubicAlgebraicAmbient in
local instance ambientSchemeIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance regularAmbientNonempty : Nonempty Y.left := Nonempty.map i.left (inferInstance : Nonempty D.left)
local instance regularAmbientIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

local instance regularAmbientMetrizable : MetrizableSpace T := by
  let : MetrizableSpace CubicAmbientTopology.CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace

local instance regularAmbientLocallyContractible : StronglyLocallyContractibleSpace T :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace
    (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y)

local instance witnessComplexRegularDerived : HasDerivedCategory A := HasDerivedCategory.standard _

private theorem f_closed : IsClosedEmbedding f :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion i

def witnessRegularLocalizationOpen : Opens T :=
  ⟨(Set.range f)ᶜ,f_closed.isClosed_range.isOpen_compl⟩

private abbrev U := witnessRegularLocalizationOpen
private abbrev P := relativeCohomologyPresheaf k T (U : Set T) 2
private abbrev B := (relativeSupportComplex T U).obj
private abbrev L := (sheafForget T).obj ((TopCat.Sheaf.pushforward C f).obj (fieldConstantSheaf ℂ Z))

def witnessRegularLocalizationTriangle := ordinaryLocalizationTriangle T U

theorem witnessRegularLocalization_pure :
    witnessRegularLocalizationTriangle.obj₃.IsLE 1 ∧ witnessRegularLocalizationTriangle.obj₃.IsGE 1 :=
  ordinaryLocalizationCone_pure_of_normalCharts T f U rfl exists_witnessRegularNormalPair

/-- The only coefficient datum is the actual complex relative class,
represented at the top open, with its prescribed nonzero normal germs. -/
def witnessRegularLocalizationOrientation (θ : P.obj (op ⊤))
    (hθ : ∀ y : Z, P.germ ⊤ (f y) (by trivial) θ ≠ 0) :
    (DerivedCategory.Plus.singleFunctor A 1).obj L ≅ witnessRegularLocalizationTriangle.obj₃ := by
  have h := witnessRegularLocalization_pure
  let : (ordinaryLocalizationTriangle T U).obj₃.IsLE 1 := h.1
  let : (ordinaryLocalizationTriangle T U).obj₃.IsGE 1 := h.2
  let a : L ≅ B.homology 2 :=
    (sheafForget T).mapIso (regularComplexOrientationLineIso_of_normalCharts f f_closed U rfl θ
      exists_witnessRegularNormalPair hθ) ≪≫ complexSingularSupportedCohomologyIso T U 2
  exact (ordinaryLocalizationOrientationIso T U L a.symm).symm

/-- The derived orientation on the regular witness pair has the
normalization of the actual supported cohomology sheaf in degree two. -/
theorem witnessRegularLocalizationOrientation_homology (θ : P.obj (op ⊤))
    (hθ : ∀ y : Z, P.germ ⊤ (f y) (by trivial) θ ≠ 0) :
    (singleCohomologyIso A 1).inv.app L ≫
      (DerivedCategory.Plus.homologyFunctor A 1).map (witnessRegularLocalizationOrientation θ hθ).hom ≫
      (ordinaryLocalizationDegreeOneIso T U).hom =
    (sheafForget T).map (regularComplexOrientationLineIso_of_normalCharts f f_closed U rfl θ
      exists_witnessRegularNormalPair hθ).hom ≫ (complexSingularSupportedCohomologyIso T U 2).hom := by
  let h := witnessRegularLocalization_pure
  let : (ordinaryLocalizationTriangle T U).obj₃.IsLE 1 := h.1
  let : (ordinaryLocalizationTriangle T U).obj₃.IsGE 1 := h.2
  let e : L ≅ B.homology 2 :=
    (sheafForget T).mapIso (regularComplexOrientationLineIso_of_normalCharts f f_closed U rfl θ
      exists_witnessRegularNormalPair hθ) ≪≫ complexSingularSupportedCohomologyIso T U 2
  let p := ordinaryLocalizationDegreeOneIso T U
  let a := ordinaryLocalizationOrientationIso T U L e.symm
  let b := (singleCohomologyIso A 1).app L
  let c := (DerivedCategory.Plus.homologyFunctor A 1).mapIso a
  have ha : c.hom ≫ b.hom = p.hom ≫ e.inv :=
    ordinaryLocalizationOrientationIso_normalized T U L e.symm
  change b.inv ≫ c.inv ≫ p.hom = e.hom
  apply (cancel_mono e.inv).mp
  calc
    _ = b.inv ≫ c.inv ≫ p.hom ≫ e.inv := by simp only [Category.assoc]
    _ = b.inv ≫ c.inv ≫ c.hom ≫ b.hom := congrArg (fun k => b.inv ≫ c.inv ≫ k) ha.symm
    _ = e.hom ≫ e.inv := by
      rw [c.inv_hom_id_assoc,b.inv_hom_id,e.hom_inv_id]
      rfl

theorem witnessRegularLocalizationOrientation_constant_homology (θ : P.obj (op ⊤))
    (hθ : ∀ y : Z, P.germ ⊤ (f y) (by trivial) θ ≠ 0) :
    (sheafForget T).map (fieldConstantRestriction ℂ f) ≫
      (singleCohomologyIso A 1).inv.app L ≫
      (DerivedCategory.Plus.homologyFunctor A 1).map (witnessRegularLocalizationOrientation θ hθ).hom ≫
      (ordinaryLocalizationDegreeOneIso T U).hom =
    (sheafForget T).map (regularComplexOrientationMap U θ) ≫
      (complexSingularSupportedCohomologyIso T U 2).hom := by
  rw [witnessRegularLocalizationOrientation_homology θ hθ, ← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun u => (sheafForget T).map u ≫ (complexSingularSupportedCohomologyIso T U 2).hom)
    (regularComplexOrientationLineIso_of_normalCharts_comm f f_closed U rfl θ
      exists_witnessRegularNormalPair hθ)

#print axioms witnessRegularLocalizationOrientation
#print axioms witnessRegularLocalization_pure
#print axioms witnessRegularLocalizationOrientation_homology
#print axioms witnessRegularLocalizationOrientation_constant_homology

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
