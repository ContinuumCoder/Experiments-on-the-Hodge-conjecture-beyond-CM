import MumfordUpstream.CubicWitnessRegularOrientationShiftComparison
import MumfordUpstream.CubicWitnessRegularAbsoluteSource

/-! The shifted orientation of the original regular pair reads the
literal Thom map, including multiplication by a complex scalar. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientSeparation CubicAmbientTopology CubicProjectiveTopology
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexRegularSupportLine
open MumfordUpstream.ClosedLocallyConstantBettiReadout MumfordUpstream.RelativeSheafRationalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev c := ModuleCat.of ℂ ℂ
private abbrev UC : C ⥤ Ab := forget₂ _ _
private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev V := schemeComplexPointsFunctor.obj D
private abbrev A := T.Sheaf Ab
private abbrev i : V ⟶ T := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev U := witnessRegularLocalizationOpen
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev L := P.obj ((sheafForget V).obj (locallyConstantSheaf V))
private abbrev hI : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion

local instance witnessLCOrientationDerived : HasDerivedCategory A := HasDerivedCategory.standard _
local instance witnessLCOrientationGroupsDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance witnessLCOrientationAdditive : Γ.Additive := ⟨by intros; rfl⟩
local instance witnessLCOrientationIntegralAmbient : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance witnessLCOrientationNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D.left)
local instance witnessLCOrientationIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance witnessLCOrientationMetricAmbient : MetrizableSpace T := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessLCOrientationMetricClosed : MetrizableSpace V := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  let : MetrizableSpace CubicRegularAmbient.cubicRegularTop :=
    inferInstanceAs (MetrizableSpace compactWitnessRegularOpen)
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessLCOrientationContractibleAmbient : StronglyLocallyContractibleSpace T :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y)
local instance witnessLCOrientationContractibleClosed : StronglyLocallyContractibleSpace V :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel D) (schemeComplexPoints D)
local instance witnessLCOrientationPathClosed : LocallyPathConnectedSpace V :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel D) (schemeComplexPoints D)

private abbrev G (n : ℤ) := Γ.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n
private abbrev S (n : ℤ) := DerivedCategory.Plus.singleFunctor A n
private abbrev B := witnessRegularComplexThomLocallyConstantOrientation
private abbrev β₂ := closedComplexLocallyConstantBetti i hI 2 4
private abbrev t := ordinaryLocalizationClosedLineShift L 5
private abbrev θ := relativeBettiToOrdinaryLocalizationGlobal T U 5
private abbrev θ' := relativeBettiToAdditiveNormalTarget T U

/-- The literal shift of the complex normal orientation, expressed in
locally constant coefficients. -/
def witnessRegularLocallyConstantLocalizationOrientation :
    (S 1).obj L ≅ witnessRegularLocalizationTriangle.obj₃ :=
  ordinaryLocalizationOrientationOfUnshifted U L B

/-- Betti comparison for the closed coefficient in degree one of the
localization complex, obtained by deshifting the degree-two comparison. -/
def witnessRegularShiftedClosedThomBetti := β₂ ≪≫ t.symm

private theorem relativeOrientation_inv :
    θ.inv = (ordinaryLocalizationGlobalShiftIso T U 5).hom ≫ θ'.inv := by
  have h : θ = θ' ≪≫ (ordinaryLocalizationGlobalShiftIso T U 5).symm := by
    apply Iso.ext
    rw [show θ' = _ from relativeBettiToAdditiveNormalTarget_eq T U]
    simp only [θ,relativeBettiToOrdinaryLocalizationGlobal,Iso.trans_hom,eqToIso.hom,
      Iso.symm_hom,Category.assoc]
    erw [eqToHom_refl,Category.id_comp]
    rfl
  exact congrArg Iso.inv h

private theorem unshifted_Betti (x : Basic.singularCohomology c (TopCat.of (⊤ : Opens V)) 4) :
    θ'.inv ((G 6).map B.hom (β₂.hom x)) = witnessRegularComplexThomBetti x := by
  have hb := witnessRegularComplexResidueReadout_of_ordinary witnessRegularComplexOrdinaryReadout_proved x
  let ζ := complexRelativeBettiToInjective T U 6
  have hζ : θ' = ζ := relativeBettiToAdditiveNormalTarget_eq T U
  have h : (G 6).map B.hom (β₂.hom x) = ζ.hom (witnessRegularComplexThomBetti x) := hb
  rw [← hζ] at h
  exact (congrArg θ'.inv h).trans (ConcreteCategory.congr_hom θ'.hom_inv_id _)

theorem witnessRegularShiftedClosedThomBetti_scalar (a : ℂ)
    (x : Basic.singularCohomology c (TopCat.of (⊤ : Opens V)) 4) :
    θ.inv ((G 5).map witnessRegularLocallyConstantLocalizationOrientation.hom
      ((G 5).map ((S 1).map (P.map (locallyConstantComplexScalar V a)))
        (witnessRegularShiftedClosedThomBetti.hom x))) =
    a • witnessRegularComplexThomBetti x := by
  let o := witnessRegularLocallyConstantLocalizationOrientation
  let m := P.map (locallyConstantComplexScalar V a)
  let s := (S 1).map m
  let u := (S 2).map m
  let β₁ := witnessRegularShiftedClosedThomBetti
  let τ := ordinaryLocalizationGlobalShiftIso T U 5
  have hs : (G 5).map s ≫ t.hom = t.hom ≫ (G 6).map u :=
    ordinaryLocalizationClosedLineShift_natural m 5
  have hA : β₁.hom ≫ (G 5).map s ≫ t.hom = β₂.hom ≫ (G 6).map u := by
    change (β₂.hom ≫ t.inv) ≫ (G 5).map s ≫ t.hom = _
    rw [Category.assoc,hs, t.inv_hom_id_assoc]
  have hB : (G 5).map o.hom ≫ θ.inv = t.hom ≫ (G 6).map B.hom ≫ θ'.inv := by
    have h := ordinaryLocalizationOrientationOfUnshifted_global U L B 5
    rw [relativeOrientation_inv,← Category.assoc]
    exact (congrArg (· ≫ θ'.inv) h).trans (Category.assoc _ _ _)
  have hC : β₂.hom ≫ (G 6).map u = UC.map (a • 𝟙 _) ≫ β₂.hom :=
    closedLocallyConstantBetti_scalar i hI 2 4 a
  have h := ConcreteCategory.congr_hom hB ((G 5).map s (β₁.hom x))
  have h' := ConcreteCategory.congr_hom (hA.trans hC) x
  change _ = θ'.inv ((G 6).map B.hom (t.hom ((G 5).map s (β₁.hom x)))) at h
  change t.hom ((G 5).map s (β₁.hom x)) = β₂.hom (a • x) at h'
  exact h.trans ((congrArg (fun w => θ'.inv ((G 6).map B.hom w)) h').trans
    ((unshifted_Betti (a • x)).trans (map_smul witnessRegularComplexThomBetti a x)))

#print axioms witnessRegularShiftedClosedThomBetti_scalar


end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
