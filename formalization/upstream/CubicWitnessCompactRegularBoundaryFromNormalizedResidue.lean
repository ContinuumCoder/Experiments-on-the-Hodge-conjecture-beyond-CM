import MumfordUpstream.CubicWitnessNativeCompactLogRelativeOpening
import MumfordUpstream.CubicWitnessRegularLocallyConstantOrientationBetti
import MumfordUpstream.CubicWitnessRationalAbsoluteReadout
import MumfordUpstream.ComplexLocalizationBettiBoundary

/-! A compatible normalized residue of the actual compact logarithmic
lift yields the original topological pole boundary for that lift. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAmbientSeparation CubicAmbientTopology CubicProjectiveTopology
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.AdditiveDerivedGammaEvaluation
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev Y := witnessRegularAmbientOver
private abbrev D₀ := witnessOriginalRegularOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev V := schemeComplexPointsFunctor.obj D₀
private abbrev A := T.Sheaf Ab
private abbrev U := witnessRegularLocalizationOpen
private abbrev E := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
private abbrev i : V ⟶ T := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev p := TopCat.Sheaf.pushforward Ab i
private abbrev L := p.obj ((sheafForget V).obj (locallyConstantSheaf V))

local instance compactNormalizedDerived : HasDerivedCategory A := HasDerivedCategory.standard _
local instance compactNormalizedCoefficientsDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance compactNormalizedEvaluationAdd : E.Additive := ⟨by intros; rfl⟩
local instance compactNormalizedAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance compactNormalizedAmbientNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D₀.left)
local instance compactNormalizedRegularIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance compactNormalizedAmbientMetric : MetrizableSpace T := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance compactNormalizedAmbientContractible : StronglyLocallyContractibleSpace T :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y)
local instance compactNormalizedMetric (W : Opens T) : MetrizableSpace ((Opens.toTopCat T).obj W) :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace
local instance compactNormalizedPath (W : Opens T) : LocallyPathConnectedSpace ((Opens.toTopCat T).obj W) :=
  @IsOpen.locallyPathConnectedSpace T _
    (locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y))
    W W.isOpen
local instance compactNormalizedContractible (W : Opens T) :
    StronglyLocallyContractibleSpace ((Opens.toTopCat T).obj W) :=
  stronglyLocallyContractibleSpace_opens_of_chartedSpace
    (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y) W

private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 5
private abbrev G := E.rightDerivedFunctorPlus ⋙ H
private abbrev M := (DerivedCategory.Plus.Q (C := A)).obj (positiveComplex witnessRegularAnalyticLogCochain)
private abbrev S := DerivedCategory.Plus.singleFunctor A 1
private abbrev α := H.map ((derivedGammaEvaluationIso T).hom.app M)
private abbrev π := UC.map (Functor.singularCohomologyPullback C witnessRegularSchemeTopComplementMap 5)
private abbrev q := Functor.singularCohomologyPullback C (Opens.inclusionTopIso V).hom 4
private abbrev β := complexRelativeComplementDerivedReadout T U 5
private abbrev γ := relativeBettiToOrdinaryLocalizationGlobal T U 5
private abbrev R := witnessRegularLocalizationTriangle
private abbrev b := witnessRegularLogLocalizationMap
private abbrev d := witnessRegularLocalizationTriangle.mor₂
private abbrev o := witnessRegularLocallyConstantLocalizationOrientation
private abbrev m (a : ℂ) := S.map (p.map (locallyConstantComplexScalar V a))
private abbrev W := relativeOpenSubspace (U : Set T) (⊤ : Opens T)
private abbrev Ttop := TopCat.of (⊤ : Opens T)
private abbrev Vtop := TopCat.of (⊤ : Opens V)
private abbrev δ := relativeCohomologyConnecting C Ttop W 5

private theorem witnessSchemeTopRelativeBoundary_of_normalized
    (κ : M ⟶ S.obj L) (a : ℂ) (hBoundary : κ ≫ m a ≫ o.hom = b ≫ d)
    (z : G.obj M) (u : Basic.singularCohomology C (TopCat.of W) 5)
    (v : Basic.singularCohomology C Vtop 4)
    (hOpen : (G.map b) z = β u)
    (hResidue : (G.map κ) z = witnessRegularShiftedClosedThomBetti.hom v) :
    δ u = a • witnessRegularComplexThomBetti v := by
  have hδ : (G.map d) (β u) = γ.hom (δ u) := ordinaryLocalizationBettiBoundary_apply T U u
  let F (f : M ⟶ R.obj₃) : G.obj M ⟶ G.obj R.obj₃ := G.map f
  let eval (f : G.obj M ⟶ G.obj R.obj₃) := f z
  have h : G.map κ ≫ G.map (m a) ≫ G.map o.hom = G.map b ≫ G.map d :=
    ((G.map_comp κ (m a ≫ o.hom)).trans
      (congrArg (G.map κ ≫ ·) (G.map_comp (m a) o.hom))).symm.trans
        ((congrArg F hBoundary).trans (G.map_comp b d))
  have hEval : G.map o.hom (G.map (m a) (G.map κ z)) = γ.hom (δ u) :=
    (congrArg eval h).trans ((congrArg (G.map d) hOpen).trans hδ)
  have h' : G.map o.hom (G.map (m a) (witnessRegularShiftedClosedThomBetti.hom v)) = γ.hom (δ u) :=
    (congrArg (fun x => G.map o.hom (G.map (m a) x)) hResidue.symm).trans hEval
  let B₀ := UC.obj (relativeSingularCohomology C Ttop W 6)
  let j₀ : G.obj R.obj₃ ⟶ B₀ := γ.inv
  let j₁ : B₀ ⟶ G.obj R.obj₃ := γ.hom
  have hI : j₁ ≫ j₀ = 𝟙 B₀ := γ.hom_inv_id
  have hz : j₀ (j₁ (δ u)) = δ u := congrArg (fun (f : B₀ ⟶ B₀) => f (δ u)) hI
  calc
    δ u = j₀ (j₁ (δ u)) := hz.symm
    _ = j₀ (G.map o.hom (G.map (m a) (witnessRegularShiftedClosedThomBetti.hom v))) :=
      congrArg (fun (x : G.obj R.obj₃) => j₀ x) h'.symm
    _ = _ := witnessRegularShiftedClosedThomBetti_scalar a v

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev x := witnessCompactRegularNativeLogHypercohomology h₀ h₁ hA hdet D hD hForm
private abbrev pole := witnessCompactLiftOriginalPoleReadout h₀ h₁ hA hdet D hD hForm
private abbrev residue := witnessCompactLiftOriginalResidueReadout h₀ h₁ hA hdet D hD hForm
private abbrev sourceOf {A B : Ab} (_ : A ⟶ B) := A
private abbrev source := sourceOf (x h₀ h₁ hA hdet D hD hForm)

/-- The compact logarithmic class evaluated in the top-open realization. -/
def witnessCompactNormalizedLogEval : source h₀ h₁ hA hdet D hD hForm → G.obj M :=
  fun w => α (x h₀ h₁ hA hdet D hD hForm w)

/-- The compact residue class in ordinary Betti cohomology of the top open. -/
def witnessCompactNormalizedResidueEval :
    source h₀ h₁ hA hdet D hD hForm → Basic.singularCohomology C Vtop 4 :=
  fun w => q (residue h₀ h₁ hA hdet D hD hForm w)

theorem witnessFilteredRegularPoleBoundary_of_normalizedResidue
    (κ : M ⟶ S.obj L) (a : ℂ) (ha : a ≠ 0)
    (hBoundary : κ ≫ m a ≫ o.hom = b ≫ d)
    (hResidue : ∀ w, G.map κ (witnessCompactNormalizedLogEval h₀ h₁ hA hdet D hD hForm w) =
      witnessRegularShiftedClosedThomBetti.hom
        (witnessCompactNormalizedResidueEval h₀ h₁ hA hdet D hD hForm w)) :
    WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet D hD hForm := by
  let hTop := witnessRelaxedActualDegreeFiveReadout h₀ h₁ hA hdet D hD hForm
  let hC := witnessRegularComplexResidueReadout_of_ordinary witnessRegularComplexOrdinaryReadout_proved
  refine witnessFilteredRegularPoleBoundary_of_normalizedThom h₀ h₁ hA hdet D hD hForm
    hTop witnessRegularComplexThomBetti witnessRegularRationalOrdinaryReadout hC a ha ?_
  intro w
  let z := witnessCompactNormalizedLogEval h₀ h₁ hA hdet D hD hForm w
  let u := π (pole h₀ h₁ hA hdet D hD hForm w)
  let v := witnessCompactNormalizedResidueEval h₀ h₁ hA hdet D hD hForm w
  have hOpen : G.map b z = β u :=
    witnessCompactRegularLogToLocalization_Betti h₀ h₁ hA hdet D hD hForm w
  have h : δ u = a • witnessRegularComplexThomBetti v :=
    witnessSchemeTopRelativeBoundary_of_normalized κ a hBoundary z u v hOpen (hResidue w)
  exact witnessRegularBoundary_fromSchemeTop witnessRegularComplexThomBetti
    (pole h₀ h₁ hA hdet D hD hForm w) (residue h₀ h₁ hA hdet D hD hForm w) a h

#print axioms witnessFilteredRegularPoleBoundary_of_normalizedResidue

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
