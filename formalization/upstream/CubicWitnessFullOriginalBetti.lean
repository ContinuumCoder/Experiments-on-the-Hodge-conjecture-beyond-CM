import MumfordUpstream.CubicWitnessRelaxedDerivedBetti
import MumfordUpstream.CubicWitnessRelaxedAnalyticCochain
import MumfordUpstream.CubicWitnessCompactResidueBettiReadout
import MumfordUpstream.CubicWitnessOriginalFullPoleBetti
import MumfordUpstream.CubicWitnessResidueAndPoleBetti
import MumfordUpstream.CubicWitnessFullOriginalHypercohomology
import MumfordUpstream.AdditiveHolomorphicCocyclePullback

/-! One compact logarithmic lift yields the strict residue class and
the pole class on the full original complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAmbientTopology CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.ProjectiveBettiPure
open MumfordUpstream.DerivedSingleAdditiveReadout MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.ZariskiLowDegreeLeray MumfordUpstream.NativeHolomorphicSheafPullback
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4600000
set_option maxRecDepth 15000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (Z : TopCat.{0}) := Z.Sheaf Ab
private abbrev Γ₀ (Z : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology Z) Ab
local instance fullBettiAdditiveDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance fullBettiTopSheaf (Z : TopCat.{0}) : HasDerivedCategory.{1} (Sh Z) :=
  HasDerivedCategory.standard _
local instance fullBettiSectionsAdditive (Z : TopCat.{0}) : (Γ₀ Z).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology Z) Ab).right_adjoint_additive
private abbrev H (Z : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ₀ Z).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev R := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev Ω := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(Ω h₀ h₁ hA hdet D hD))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD
  (witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm)
private abbrev J := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev W := (H (Y h₀ h₁ hA hdet D hD) 5).obj (R h₀ h₁ hA hdet D hD hForm).X₂
private abbrev b := witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev A₀ := TopCat.of (schemeComplexPoints witnessOriginalComplementOver)
private abbrev O := (ambientComplement : Set ambientTop)
private abbrev j : A₀ ⟶ TopCat.of (↥O) :=
  (TopCat.isoOfHomeo (X := TopCat.of (↥O)) (Y := A₀) witnessOriginalComplementHomeomorph).inv

local instance fullBettiModelFinite : FiniteDimensional ℝ (F h₀ h₁ hA hdet D hD) := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance fullBettiCommonMetrizable : MetrizableSpace (T h₀ h₁ hA hdet D hD) := by
  let : MetrizableSpace CompactAmbient := CubicAmbientSeparation.compactAmbient_metrizableSpace
  let : MetrizableSpace (schemeComplexPoints witnessOriginalComplementOver) :=
    witnessOriginalComplementHomeomorph.symm.isEmbedding.metrizableSpace
  let p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
  let : IsIso p.left := inferInstanceAs (IsIso ((Over.forget _).map p))
  let : IsOpenImmersion p.left := inferInstance
  let : MetrizableSpace (schemeComplexPoints (U h₀ h₁ hA hdet D hD)) :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion p).isEmbedding.metrizableSpace
  have h : Topology.IsEmbedding (Subtype.val : (↥(Ω h₀ h₁ hA hdet D hD)) → schemeComplexPoints (U h₀ h₁ hA hdet D hD)) :=
    Topology.IsEmbedding.subtypeVal
  exact h.metrizableSpace
local instance fullBettiCommonContractible : StronglyLocallyContractibleSpace (T h₀ h₁ hA hdet D hD) :=
  OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace
    (F h₀ h₁ hA hdet D hD) (TopCat.of (schemeComplexPoints (U h₀ h₁ hA hdet D hD))) (Ω h₀ h₁ hA hdet D hD)

private abbrev E := RegularSmoothness.NativeModel witnessOriginalComplementOver
local instance fullOriginalModelFinite : FiniteDimensional ℝ E := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance fullOriginalMetrizable : MetrizableSpace A₀ := by
  let : MetrizableSpace CompactAmbient := CubicAmbientSeparation.compactAmbient_metrizableSpace
  exact witnessOriginalComplementHomeomorph.symm.isEmbedding.metrizableSpace
local instance fullOriginalLocallyContractible : StronglyLocallyContractibleSpace A₀ :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace E A₀

private abbrev H₅ := DerivedCategory.Plus.homologyFunctor Ab 5
private abbrev Md := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev B₀ := (SheafOfModules.toSheaf (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.ringCatSheaf).obj
  (Md h₀ h₁ hA hdet D hD)
private abbrev G₀ := (Γ₀ (Y h₀ h₁ hA hdet D hD)).obj (B₀ h₀ h₁ hA hdet D hD)
private abbrev σ := (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology (Y h₀ h₁ hA hdet D hD))
  Ab isTerminalTop).app (B₀ h₀ h₁ hA hdet D hD)
private abbrev z₀ (s : Γ(Md h₀ h₁ hA hdet D hD,⊤)) :=
  witnessNativePoleCocycleOnCommonOpen h₀ h₁ hA hdet D hD (J h₀ h₁ hA hdet D hD hForm) s
private abbrev L := additiveHolomorphicPlus (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)
private abbrev Cx := ((Γ₀ (T h₀ h₁ hA hdet D hD)).mapCochainComplexPlus.obj (L h₀ h₁ hA hdet D hD)).obj
private abbrev f := witnessCommonComplementToZariski h₀ h₁ hA hdet D hD
private abbrev P := TopCat.Sheaf.pushforward Ab (f h₀ h₁ hA hdet D hD)
private abbrev d := witnessRelaxedDifferential h₀ h₁ hA hdet D hD hForm
private abbrev g := witnessRelaxedOpenOrdinaryCochain h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm)

private theorem relaxedOrdinaryRepresentative_eq_global
    (hTop : witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm))
    (s : Γ(Md h₀ h₁ hA hdet D hD,⊤)) :
    witnessRelaxedOpenOrdinaryRepresentative h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm)
        ((σ h₀ h₁ hA hdet D hD).inv s) =
      holomorphicClassToAdditiveOrdinarySections (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD) 5
        (Representatives.cochainClass (Holomorphic.DeRhamComplex.complex (F h₀ h₁ hA hdet D hD)
          (T h₀ h₁ hA hdet D hD)) 5 (z₀ h₀ h₁ hA hdet D hD hForm s)) := by
  let T₀ := T h₀ h₁ hA hdet D hD
  let F₀ := F h₀ h₁ hA hdet D hD
  let a := (σ h₀ h₁ hA hdet D hD).inv s
  let r₀ := z₀ h₀ h₁ hA hdet D hD hForm s
  let q := additiveGlobalHolomorphicCocycle T₀ F₀ 5 r₀
  let K := Cx h₀ h₁ hA hdet D hD
  have hq : K.iCycles 5 q =
      ((singleObjXSelf (.up ℤ) 5 (G₀ h₀ h₁ hA hdet D hD)).inv ≫
        (g h₀ h₁ hA hdet D hD hForm).hom.f 5) a :=
    (additiveGlobalHolomorphicCocycle_section T₀ F₀ 5 r₀).trans (hTop s).symm
  have hu := singleDerivedHomology_atAdditiveCycle (G₀ h₀ h₁ hA hdet D hD) 5
    (g h₀ h₁ hA hdet D hD hForm) a q hq
  let v := (DerivedCategory.homologyFunctorFactors Ab 5).app K
  have hv := additiveGlobalHolomorphicCocycle_class T₀ F₀ 5 r₀
  apply (AddCommGrpCat.mono_iff_injective v.hom).mp inferInstance
  exact hu.trans hv

/-- The ordinary Betti class on the full original complement. -/
def witnessStrictFullOriginalBettiReadout (w : W h₀ h₁ hA hdet D hD hForm) :=
  (additiveHolomorphicBettiIso A₀ E 5).hom
    (witnessStrictFullOriginalHypercohomology h₀ h₁ hA hdet D hD hForm w)

/-- The full original complement readout of a compact log class equals
its readout after relaxation and pullback from the common open. -/
theorem witnessStrictFullOriginalBetti_eq_poleReadout
    (hTop : witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm))
    (w : W h₀ h₁ hA hdet D hD hForm) :
    witnessStrictFullOriginalBettiReadout h₀ h₁ hA hdet D hD hForm w =
    witnessCompactLiftOriginalPoleReadout h₀ h₁ hA hdet D hD hForm w := by
  let Z := Y h₀ h₁ hA hdet D hD
  let T₀ := T h₀ h₁ hA hdet D hD
  let B := b h₀ h₁ hA hdet D hD hForm
  let L₀ := L h₀ h₁ hA hdet D hD
  let D₀ := d h₀ h₁ hA hdet D hD hForm
  let r₀ := (H Z 5).map (t h₀ h₁ hA hdet D hD hForm) w
  let r₁ := witnessRelaxedOpenHypercohomology h₀ h₁ hA hdet D hD hForm B
  let k := lastTermGlobalSectionsMap (Γ₀ Z) D₀ 5
  have hEpi : Epi k := witnessRelaxedGlobalRepresentatives_epi h₀ h₁ hA hdet D hD hForm
  obtain ⟨s₀,hs₀⟩ := (AddCommGrpCat.epi_iff_surjective k).mp hEpi r₀
  let s := (σ h₀ h₁ hA hdet D hD).hom s₀
  let z := z₀ h₀ h₁ hA hdet D hD hForm s
  letI : HasDerivedCategory.{1} (Sh Z) := HasDerivedCategory.standard _
  letI : HasDerivedCategory.{1} (Sh T₀) := HasDerivedCategory.standard _
  letI : (Γ₀ Z).Additive := fullBettiSectionsAdditive _
  letI : (Γ₀ T₀).Additive := fullBettiSectionsAdditive _
  let u := (H₅).map ((Γ₀ T₀).rightDerivedFunctorPlusUnit.app L₀)
  let o := holomorphicClassToAdditiveOrdinarySections T₀ (F h₀ h₁ hA hdet D hD) 5
    (Representatives.cochainClass (Holomorphic.DeRhamComplex.complex (F h₀ h₁ hA hdet D hD) T₀) 5 z)
  letI : (Γ₀ Z).IsRightAdjoint := (constantSheafΓAdj (Opens.grothendieckTopology Z) Ab).isRightAdjoint
  letI : PreservesFiniteLimits (Γ₀ Z) := inferInstance
  letI : (P h₀ h₁ hA hdet D hD).Additive := ⟨by intros; rfl⟩
  letI : (P h₀ h₁ hA hdet D hD).PreservesInjectiveObjects :=
    sheafPushforward_preservesInjectiveObjects (f h₀ h₁ hA hdet D hD)
  have he := lastTermGlobalSectionsMap_alongPushforward (P h₀ h₁ hA hdet D hD)
    (Γ₀ Z) (Γ₀ T₀) (sheafPushforwardGlobalSectionsIso (f h₀ h₁ hA hdet D hD)) D₀ 5 B
  have h₀' := ConcreteCategory.congr_hom he ((σ h₀ h₁ hA hdet D hD).inv s)
  rw [Iso.hom_inv_id_apply] at h₀'
  have h₁' := relaxedOrdinaryRepresentative_eq_global h₀ h₁ hA hdet D hD hForm hTop s
  rw [Iso.hom_inv_id_apply] at h₁'
  have hRead : r₁ r₀ = u o := by
    change r₁ (k s₀) = u _ at h₀'
    rw [hs₀] at h₀'
    exact h₀'.trans (congrArg u h₁')
  have hFull := ConcreteCategory.congr_hom
    (witnessStrictFullOriginalHypercohomology_eq_common h₀ h₁ hA hdet D hD hForm) w
  unfold witnessStrictFullOriginalBettiReadout
  rw [hFull]
  change (additiveHolomorphicBettiIso A₀ E 5).hom
      (witnessCommonFullOriginalHypercohomology h₀ h₁ hA hdet D hD (r₁ r₀)) =
    Functor.singularCohomologyPullback C (witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD) 5
      ((additiveHolomorphicBettiIso T₀ (F h₀ h₁ hA hdet D hD) 5).hom (r₁ r₀))
  rw [hRead]
  exact additiveHolomorphicHypercohomologyPullback_Betti
    (witnessOriginalFullToCommonTop h₀ h₁ hA hdet D hD)
    (witnessOriginalFullToCommonTop_holomorphic h₀ h₁ hA hdet D hD) 5 z

#print axioms witnessStrictFullOriginalBetti_eq_poleReadout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

