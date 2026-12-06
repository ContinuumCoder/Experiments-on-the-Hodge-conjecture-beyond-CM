import MumfordUpstream.CubicWitnessRelaxedDerivedOpen
import MumfordUpstream.AdditiveHolomorphicGlobalCocycle
import MumfordUpstream.AdditiveHolomorphicGlobalTopSection
import MumfordUpstream.ExteriorOpenModuleTopReadout

/-! On the actual common complement, the derived class of the relaxed
representative is the ordinary Betti class of its constrained double pole. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAmbientTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.DerivedSingleAdditiveReadout
open MumfordUpstream.LastTermHypercohomologyPushforward MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000
set_option maxRecDepth 10000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev S (X : TopCat.{0}) := Sheaf (J X) Ab
private abbrev Γ₀ (X : TopCat.{0}) : S X ⥤ Ab := Sheaf.Γ (J X) Ab

local instance relaxedDerivedBettiAdditive : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance relaxedDerivedBettiSheaf (X : TopCat.{0}) : HasDerivedCategory.{1} (S X) := HasDerivedCategory.standard _
local instance relaxedDerivedBettiSections (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (J X) Ab).right_adjoint_additive

private abbrev H (X : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ₀ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X := (witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD).toTopCat
private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev W := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(W h₀ h₁ hA hdet D hD))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev P := TopCat.Sheaf.pushforward Ab (f h₀ h₁ hA hdet D hD)
private abbrev L := additiveHolomorphicPlus (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)
private abbrev d := witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev R := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev B := (SheafOfModules.toSheaf (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.ringCatSheaf).obj
  (M h₀ h₁ hA hdet D hD)
private abbrev A := (Γ₀ (Y h₀ h₁ hA hdet D hD)).obj (B h₀ h₁ hA hdet D hD)
private abbrev σ := (Sheaf.ΓNatIsoSheafSections (J (Y h₀ h₁ hA hdet D hD)) Ab isTerminalTop).app
  (B h₀ h₁ hA hdet D hD)
private abbrev hI := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev E := ComplexShape.embeddingUpIntGE 0

local instance relaxedDerivedBettiAnalyticSheaf : HasDerivedCategory.{1} (S (T h₀ h₁ hA hdet D hD)) :=
  HasDerivedCategory.standard _
local instance relaxedDerivedBettiAnalyticSections : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive :=
  (constantSheafΓAdj (J (T h₀ h₁ hA hdet D hD)) Ab).right_adjoint_additive
local instance relaxedDerivedBettiFiniteModel : FiniteDimensional ℝ (F h₀ h₁ hA hdet D hD) := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance relaxedDerivedBettiMetrizable : MetrizableSpace (T h₀ h₁ hA hdet D hD) := by
  let : MetrizableSpace CompactAmbient := CubicAmbientSeparation.compactAmbient_metrizableSpace
  let : MetrizableSpace (schemeComplexPoints witnessOriginalComplementOver) :=
    witnessOriginalComplementHomeomorph.symm.isEmbedding.metrizableSpace
  let p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
  let : IsIso p.left := inferInstanceAs (IsIso ((Over.forget _).map p))
  let : IsOpenImmersion p.left := inferInstance
  let : MetrizableSpace (schemeComplexPoints (U h₀ h₁ hA hdet D hD)) :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion p).isEmbedding.metrizableSpace
  have h : Topology.IsEmbedding (Subtype.val : (↥(W h₀ h₁ hA hdet D hD)) → schemeComplexPoints (U h₀ h₁ hA hdet D hD)) :=
    Topology.IsEmbedding.subtypeVal
  exact h.metrizableSpace
local instance relaxedDerivedBettiContractible : StronglyLocallyContractibleSpace (T h₀ h₁ hA hdet D hD) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace
    (F h₀ h₁ hA hdet D hD) (TopCat.of (schemeComplexPoints (U h₀ h₁ hA hdet D hD))) (W h₀ h₁ hA hdet D hD)
local instance relaxedDerivedBettiPushforwardAdditive : (P h₀ h₁ hA hdet D hD).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl
local instance relaxedDerivedBettiPushforwardZero : (P h₀ h₁ hA hdet D hD).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

variable (b : twoTerm (d h₀ h₁ hA hdet D hD hForm) 5 ⟶
  (P h₀ h₁ hA hdet D hD).mapCochainComplexPlus.obj (L h₀ h₁ hA hdet D hD))

private abbrev g := witnessRelaxedOpenOrdinaryCochain h₀ h₁ hA hdet D hD hForm b
private abbrev z₀ (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  witnessNativePoleCocycleOnCommonOpen h₀ h₁ hA hdet D hD (hI h₀ h₁ hA hdet D hD hForm) u
private abbrev β := additiveHolomorphicBettiIso (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD) 5
private abbrev ρ := witnessCompactModificationAnalyticProjection h₀ h₁ hA hdet D hD
private abbrev k := subspaceMap (ρ h₀ h₁ hA hdet D hD)
  (A := ρ h₀ h₁ hA hdet D hD ⁻¹' (ambientComplement : Set ambientTop)) (B := (ambientComplement : Set ambientTop))
  (fun _ hx => hx)
private abbrev W₀ := ((Γ₀ (T h₀ h₁ hA hdet D hD)).mapCochainComplexPlus.obj (L h₀ h₁ hA hdet D hD)).obj

local instance relaxedDerivedBettiPushforwardInjectives :
    (P h₀ h₁ hA hdet D hD).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects (f h₀ h₁ hA hdet D hD)

local instance relaxedDerivedBettiTopSheaf (Z : TopCat.{0}) : HasDerivedCategory.{1} (TopCat.Sheaf Ab Z) :=
  HasDerivedCategory.standard _

/-- The ordinary degree-five representative applies the actual top-term
arrow to the section under the canonical direct-image identification. -/
theorem witnessRelaxedOpenOrdinaryCochain_five_of_lastTerm
    (m : B h₀ h₁ hA hdet D hD ⟶ (P h₀ h₁ hA hdet D hD).obj ((L h₀ h₁ hA hdet D hD).obj.X 5))
    (hm : (lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5 ≫ b).hom.f 5 =
      (singleObjXSelf (.up ℤ) 5 (B h₀ h₁ hA hdet D hD)).hom ≫ m) :
    (singleObjXSelf (.up ℤ) 5 (A h₀ h₁ hA hdet D hD)).inv ≫ (g h₀ h₁ hA hdet D hD hForm b).hom.f 5 =
      (Γ₀ (Y h₀ h₁ hA hdet D hD)).map m ≫
        (sheafPushforwardGlobalSectionsIso (f h₀ h₁ hA hdet D hD)).hom.app ((L h₀ h₁ hA hdet D hD).obj.X 5) := by
  letI : (Γ₀ (Y h₀ h₁ hA hdet D hD)).Additive := relaxedDerivedBettiSections _
  letI : (Γ₀ (T h₀ h₁ hA hdet D hD)).Additive := relaxedDerivedBettiAnalyticSections _ _ _ _ _ _
  exact globalCochainAlongPushforward_single_f (P h₀ h₁ hA hdet D hD) (Γ₀ (Y h₀ h₁ hA hdet D hD))
    (Γ₀ (T h₀ h₁ hA hdet D hD)) (sheafPushforwardGlobalSectionsIso (f h₀ h₁ hA hdet D hD))
    (B h₀ h₁ hA hdet D hD) 5 (lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5 ≫ b) m hm

/-- Only the degree-five coefficient of the native cochain map is needed
to compare the two representatives. -/
def witnessRelaxedDegreeFiveReadout : Prop :=
  ∀ u : Γ(M h₀ h₁ hA hdet D hD,⊤),
    ((singleObjXSelf (.up ℤ) 5 (A h₀ h₁ hA hdet D hD)).inv ≫ (g h₀ h₁ hA hdet D hD hForm b).hom.f 5)
        ((σ h₀ h₁ hA hdet D hD).inv u) =
      (holomorphicGlobalAdditiveCochainSections (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)).f 5
        (((Holomorphic.DeRhamComplex.complex (F h₀ h₁ hA hdet D hD) (T h₀ h₁ hA hdet D hD)).extendXIso E
          (show E.f (5 : ℕ) = (5 : ℤ) by decide)).inv (z₀ h₀ h₁ hA hdet D hD hForm u).val)

private abbrev K := Holomorphic.SheafComplex.sheafComplex (F h₀ h₁ hA hdet D hD) (T h₀ h₁ hA hdet D hD)
private abbrev U₀ := complexSheafUnderlying (T h₀ h₁ hA hdet D hD)
private abbrev topSheaf := (U₀ h₀ h₁ hA hdet D hD).obj ((K h₀ h₁ hA hdet D hD).X 5)
private abbrev topIso := (U₀ h₀ h₁ hA hdet D hD).mapIso ((K h₀ h₁ hA hdet D hD).extendXIso E
  (show E.f (5 : ℕ) = (5 : ℤ) by decide))
private abbrev σ₀ (Z : TopCat.{0}) := Sheaf.ΓNatIsoSheafSections (J Z) Ab isTerminalTop

private theorem directImageGlobalSection_top {X₀ Y₀ : TopCat.{0}} (j : X₀ ⟶ Y₀) (N : S X₀) :
    (sheafPushforwardGlobalSectionsIso j).hom.app N ≫ (σ₀ X₀).hom.app N =
      (σ₀ Y₀).hom.app ((TopCat.Sheaf.pushforward Ab j).obj N) := by
  change (((σ₀ Y₀).hom.app ((TopCat.Sheaf.pushforward Ab j).obj N) ≫ 𝟙 _) ≫ (σ₀ X₀).inv.app N) ≫
    (σ₀ X₀).hom.app N = _
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact Category.comp_id _

/-- It suffices to compare the actual degree-five sheaf morphism on the
top opens. The extension degree is read by the canonical term iso. -/
theorem witnessRelaxedDegreeFiveReadout_of_topSection
    (m : B h₀ h₁ hA hdet D hD ⟶ (P h₀ h₁ hA hdet D hD).obj ((L h₀ h₁ hA hdet D hD).obj.X 5))
    (hm : (lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5 ≫ b).hom.f 5 =
      (singleObjXSelf (.up ℤ) 5 (B h₀ h₁ hA hdet D hD)).hom ≫ m)
    (hTop : ∀ u : Γ(M h₀ h₁ hA hdet D hD,⊤),
      (topIso h₀ h₁ hA hdet D hD).hom.hom.app (op ⊤) (m.hom.app (op ⊤) u) =
        (holomorphicSheafSections (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)).f 5
          (z₀ h₀ h₁ hA hdet D hD hForm u).val) :
    witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm b := by
  intro u
  rw [witnessRelaxedOpenOrdinaryCochain_five_of_lastTerm h₀ h₁ hA hdet D hD hForm b m hm]
  let X₀ := T h₀ h₁ hA hdet D hD
  let Y₀ := Y h₀ h₁ hA hdet D hD
  let N := (L h₀ h₁ hA hdet D hD).obj.X 5
  let G := (Γ₀ X₀)
  let Z := topSheaf h₀ h₁ hA hdet D hD
  let i := topIso h₀ h₁ hA hdet D hD
  let j := f h₀ h₁ hA hdet D hD
  let e := (sheafPushforwardGlobalSectionsIso j).hom.app N
  let s := (σ₀ X₀).hom.app Z
  let evaluation := G.map i.hom ≫ s
  let : IsIso evaluation := inferInstanceAs (IsIso (G.map i.hom ≫ (σ₀ X₀).hom.app Z))
  apply (ConcreteCategory.bijective_of_isIso evaluation).injective
  have hRight := holomorphicGlobalAdditiveCochainSections_top X₀ (F h₀ h₁ hA hdet D hD) 5
    (z₀ h₀ h₁ hA hdet D hD hForm u).val
  rw [← hTop u] at hRight
  have hi := (σ₀ X₀).hom.naturality i.hom
  change G.map i.hom ≫ s = (σ₀ X₀).hom.app N ≫ i.hom.hom.app (op ⊤) at hi
  have hj := directImageGlobalSection_top j N
  have hm' := (σ₀ Y₀).hom.naturality m
  change (Γ₀ Y₀).map m ≫ (σ₀ Y₀).hom.app ((P h₀ h₁ hA hdet D hD).obj N) =
    (σ h₀ h₁ hA hdet D hD).hom ≫ m.hom.app (op ⊤) at hm'
  have hEval : ((Γ₀ Y₀).map m ≫ e) ≫ evaluation =
      (σ h₀ h₁ hA hdet D hD).hom ≫ m.hom.app (op ⊤) ≫ i.hom.hom.app (op ⊤) := by
    change ((Γ₀ Y₀).map m ≫ e) ≫ (G.map i.hom ≫ s) = _
    rw [hi,Category.assoc, reassoc_of% hj,← Category.assoc,hm',Category.assoc]
  have h := ConcreteCategory.congr_hom hEval ((σ h₀ h₁ hA hdet D hD).inv u)
  refine (show evaluation (((Γ₀ Y₀).map m ≫ e) ((σ h₀ h₁ hA hdet D hD).inv u)) =
    i.hom.hom.app (op ⊤) (m.hom.app (op ⊤) u) by
      have hh : (σ h₀ h₁ hA hdet D hD).hom ((σ h₀ h₁ hA hdet D hD).inv u) = u :=
        Iso.inv_hom_id_apply (σ h₀ h₁ hA hdet D hD) u
      have h' := congrArg (fun z => i.hom.hom.app (op ⊤) (m.hom.app (op ⊤) z)) hh
      exact h.trans h').trans hRight.symm

/-- The degree-five component on the double-pole term itself, with the
canonical single-complex identification removed. -/
def witnessRelaxedLastTermCoefficient :
    B h₀ h₁ hA hdet D hD ⟶ (P h₀ h₁ hA hdet D hD).obj ((L h₀ h₁ hA hdet D hD).obj.X 5) :=
  (singleObjXSelf (.up ℤ) 5 (B h₀ h₁ hA hdet D hD)).inv ≫
    (lastTermInclusion (d h₀ h₁ hA hdet D hD hForm) 5 ≫ b).hom.f 5

/-- Remove the integer-index extension at the top section of the
actual holomorphic complex. -/
abbrev witnessRelaxedLastTermTopDegreeRead
    (s : ((P h₀ h₁ hA hdet D hD).obj ((L h₀ h₁ hA hdet D hD).obj.X 5)).obj.obj (op ⊤)) :=
  (topIso h₀ h₁ hA hdet D hD).hom.hom.app (op ⊤) s

theorem witnessRelaxedDegreeFiveReadout_of_lastTermSection
    (hTop : ∀ u : Γ(M h₀ h₁ hA hdet D hD,⊤),
      (topIso h₀ h₁ hA hdet D hD).hom.hom.app (op ⊤)
        ((witnessRelaxedLastTermCoefficient h₀ h₁ hA hdet D hD hForm b).hom.app (op ⊤) u) =
          (holomorphicSheafSections (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)).f 5
            (z₀ h₀ h₁ hA hdet D hD hForm u).val) :
    witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm b := by
  apply witnessRelaxedDegreeFiveReadout_of_topSection h₀ h₁ hA hdet D hD hForm b _ _ hTop
  exact (Iso.hom_inv_id_assoc _ _).symm

/-- Read the degree-five class from the evaluated last-term coefficient. -/
theorem witnessRelaxedDegreeFiveReadout_of_lastTermValue
    (hTop : ∀ u : Γ(M h₀ h₁ hA hdet D hD,⊤),
      witnessRelaxedLastTermTopDegreeRead h₀ h₁ hA hdet D hD
        (AlgebraicExteriorModuleSheaf.additiveSheafTopSectionValue
          (witnessRelaxedLastTermCoefficient h₀ h₁ hA hdet D hD hForm b) u) =
        (holomorphicSheafSections (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)).f 5
          (z₀ h₀ h₁ hA hdet D hD hForm u).val) :
    witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm b :=
  witnessRelaxedDegreeFiveReadout_of_lastTermSection h₀ h₁ hA hdet D hD hForm b hTop

#print axioms witnessRelaxedDegreeFiveReadout_of_lastTermValue

theorem witnessStrictLogF3_globalPole_Betti
    (hTop : witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm b)
    (z : (H (X h₀ h₁ hA hdet D hD) 4).obj (witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm)) :
    ∃ (w : (H (Y h₀ h₁ hA hdet D hD) 5).obj (R h₀ h₁ hA hdet D hD hForm).X₂)
      (s : Γ(M h₀ h₁ hA hdet D hD,⊤)),
      (H (Y h₀ h₁ hA hdet D hD) 5).map (R h₀ h₁ hA hdet D hD hForm).g w =
        witnessStrictLogF3ResidueTarget h₀ h₁ hA hdet D hD hForm z ∧
      Functor.singularCohomologyPullback C (witnessCommonOpenTopReadoutHom h₀ h₁ hA hdet D hD) 5
        ((β h₀ h₁ hA hdet D hD).hom (witnessRelaxedOpenHypercohomology h₀ h₁ hA hdet D hD hForm b
          ((H (Y h₀ h₁ hA hdet D hD) 5).map (t h₀ h₁ hA hdet D hD hForm) w))) =
      Functor.singularCohomologyPullback C (k h₀ h₁ hA hdet D hD) 5
        (ambientPoleToComplementBetti (witnessPoleHypercohomologyForm.symm
          (witnessRelaxedFiveGlobalAnalyticPole h₀ h₁ hA hdet D hD hForm (hI h₀ h₁ hA hdet D hD hForm) s))) := by
  obtain ⟨w,s,hw,hs⟩ := witnessStrictLogF3_globalPole_onCommonOpen h₀ h₁ hA hdet D hD hForm b z
  refine ⟨w,s,hw,?_⟩
  rw [hs]
  let T₀ := T h₀ h₁ hA hdet D hD
  let F₀ := F h₀ h₁ hA hdet D hD
  let a := (σ h₀ h₁ hA hdet D hD).inv s
  let r := z₀ h₀ h₁ hA hdet D hD hForm s
  let q := additiveGlobalHolomorphicCocycle T₀ F₀ 5 r
  let K₀ := W₀ h₀ h₁ hA hdet D hD
  let c := Representatives.cochainClass (Holomorphic.DeRhamComplex.complex F₀ T₀) 5 r
  have hq : K₀.iCycles 5 q =
      ((singleObjXSelf (.up ℤ) 5 (A h₀ h₁ hA hdet D hD)).inv ≫ (g h₀ h₁ hA hdet D hD hForm b).hom.f 5) a :=
    (additiveGlobalHolomorphicCocycle_section T₀ F₀ 5 r).trans (hTop s).symm
  have hu := singleDerivedHomology_atAdditiveCycle (A h₀ h₁ hA hdet D hD) 5
    (g h₀ h₁ hA hdet D hD hForm b) a q hq
  let v := (DerivedCategory.homologyFunctorFactors Ab 5).app K₀
  have hv := additiveGlobalHolomorphicCocycle_class T₀ F₀ 5 r
  have hOrd : witnessRelaxedOpenOrdinaryRepresentative h₀ h₁ hA hdet D hD hForm b a =
      holomorphicClassToAdditiveOrdinarySections T₀ F₀ 5 c := by
    apply (AddCommGrpCat.mono_iff_injective v.hom).mp inferInstance
    exact hu.trans hv
  rw [hOrd]
  have hClass := ConcreteCategory.congr_hom (holomorphicClassToAdditiveOrdinarySections_Betti T₀ F₀ 5) c
  have hB := witnessRelaxedNativePoleCommonBetti h₀ h₁ hA hdet D hD hForm (hI h₀ h₁ hA hdet D hD hForm) s
  exact (congrArg (Functor.singularCohomologyPullback C (witnessCommonOpenTopReadoutHom h₀ h₁ hA hdet D hD) 5)
    hClass).trans hB

#print axioms witnessStrictLogF3_globalPole_Betti
#print axioms witnessRelaxedOpenOrdinaryCochain_five_of_lastTerm
#print axioms witnessRelaxedDegreeFiveReadout_of_topSection
#print axioms witnessRelaxedDegreeFiveReadout_of_lastTermSection

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
