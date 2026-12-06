import MumfordUpstream.CubicWitnessNativeCompactLogResidueGlobal
import MumfordUpstream.ClosedHolomorphicResidueGlobalReadout
import MumfordUpstream.HolomorphicLocallyConstantAbsoluteReadout
import MumfordUpstream.ClosedLocallyConstantBettiReadout

/-! The shifted closed line in the regular residue triangle reads out
the same native Betti class as restriction of the compact residue. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.AbsoluteHolomorphicBettiCoefficients MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.ClosedZariskiHypercohomology MumfordUpstream.ClosedGlobalTopNaturality
open MumfordUpstream.ClosedLocallyConstantBettiReadout MumfordUpstream.AdditiveClosedSingleReadout
open MumfordUpstream.LastTermHypercohomologyPushforward MumfordUpstream.HypercohomologyCochainShift
open MumfordUpstream.LocallyConstantAbsoluteTarget MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Sheaf
open scoped Manifold ContDiff

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4100000
set_option maxRecDepth 16000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ' (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
local instance residueLCGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance residueLCSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance residueLCSections (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance residueLCTopSections (X : TopCat.{0}) : (Γ' X).Additive := ⟨by intros; rfl⟩
local instance residueLCAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance residueLCInj {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f

private abbrev D := witnessOriginalRegularOver
private abbrev V := schemeComplexPointsFunctor.obj D
private abbrev W := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev E := RegularSmoothness.NativeModel D
private abbrev i : V ⟶ W := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev hi : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion
private abbrev K := positiveComplex witnessRegularAnalyticClosedCochains
private abbrev L₀ := positiveComplex (analyticOrdinaryHolomorphicCochains D)
private abbrev Cp := (sheafForget V).obj (locallyConstantSheaf V)
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev B (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n
private abbrev Z := (DerivedCategory.Plus.singleFunctor (A W) 1).obj ((P i).obj Cp)
private abbrev topV := TopCat.of (⊤ : Opens V)

local instance residueLCChart : ChartedSpace E V :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints D))
local instance residueLCManifold : IsManifold 𝓘(ℂ,E) ∞ V :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints D))
local instance residueLCFiniteReal : FiniteDimensional ℝ E := inferInstanceAs (FiniteDimensional ℝ (Fin _ → ℂ))
local instance residueLCLocalContractible : StronglyLocallyContractibleSpace V := stronglyLocallyContractibleSpace_of_chartedSpace E V
local instance residueLCMetric : MetrizableSpace V := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace

private abbrev L := additiveHolomorphicPlus V E
private abbrev m := holomorphicUnderlyingPositiveIso V E
private abbrev sh := shiftFunctor (CochainComplex.Plus (A V)) (-1 : ℤ)
private abbrev e := closedAnalyticResidueDescentIso i witnessRegularClosedHolomorphicPlusIso
private abbrev p := (P i).mapCochainComplexPlus
private abbrev b := e ≪≫ p.mapIso (sh.mapIso m)

/-- Closed logarithmic residue in the same shift used by the native analytic readout. -/
def witnessRegularSignedClosedResidueIso : (Q W).obj (K⟦(-1 : ℤ)⟧) ≅ Z :=
  (Q W).mapIso b ≪≫ closedShiftedHolomorphicToLocallyConstant D i hi

private abbrev loc := closedComplexLocallyConstantBetti i hi 1 4
private abbrev jt := UC.map (homologyMap (Functor.singularPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso V).hom) 4)

theorem witnessRegularSignedClosedResidueIso_readout :
    (B W 5).map witnessRegularSignedClosedResidueIso.hom ≫
      (H 5).map ((derivedGlobalTopIso W).hom.app Z) ≫ loc.inv =
    witnessNativeRegularClosedBetti ≫ jt := by
  let G := B W 5
  let a := (closedShiftedHolomorphicToLocallyConstant D i hi).hom
  let σ := (hypercohomologyCochainShiftIso (Γ V) (-1) 5 4 (by decide)).hom
  let β := (additiveHolomorphicBettiIso V E 4).hom
  let A₀ := (additiveAbsoluteTargetIso (Iso.refl Cp) 4).hom
  let t := (H 5).map ((derivedGlobalTopIso W).hom.app Z)
  let j := (additiveClosedSingleReadout i hi 1 4).hom.app Cp
  let ζ := (complexBettiToLocallyConstant V 4).hom
  let τ := sheafPushforwardGlobalSectionsIso i
  let hw := hypercohomologyAlongPushforward (P i) (Γ W) (Γ V) τ 5 e.hom
  let hq := hypercohomologyAlongPushforward (P i) (Γ W) (Γ V) τ 5 b.hom
  have h₁ : G.map a ≫ t ≫ j =
    (H 5).map (closedPushforwardHypercohomologyIso i hi (L₀⟦(-1 : ℤ)⟧)).hom ≫
      σ.app L₀ ≫ (B V 4).map (holomorphicOrdinaryToLocallyConstant D).hom :=
    closedShiftedHolomorphicToLocallyConstant_global D i hi
  have h₂ : hq = hw ≫ (B V 5).map ((Q V).map (sh.map m.hom)) :=
    hypercohomologyAlongPushforward_postcomp (P i) (Γ W) (Γ V) τ 5 e.hom (sh.map m.hom)
  have h₃ : G.map ((Q W).map b.hom) ≫
      (H 5).map (closedPushforwardHypercohomologyIso i hi (L₀⟦(-1 : ℤ)⟧)).hom = hq := by
    have h := hypercohomologyAlongPushforward_precomp (P i) (Γ W) (Γ V) τ 5 b.hom (𝟙 _)
    have he := closedPushforwardCochainReadout i hi (L₀⟦(-1 : ℤ)⟧) 5
    rw [Category.comp_id] at h
    have h' : hq = G.map ((Q W).map b.hom) ≫
        hypercohomologyAlongPushforward (P i) (Γ W) (Γ V) τ 5 (𝟙 (p.obj (L₀⟦(-1 : ℤ)⟧))) := h
    exact (h'.trans (congrArg (G.map ((Q W).map b.hom) ≫ ·) he)).symm
  have hn : (B V 5).map ((Q V).map (sh.map m.hom)) ≫ σ.app L₀ =
      σ.app L ≫ (B V 4).map ((Q V).map m.hom) := σ.naturality m.hom
  have h₄ : (B V 4).map (holomorphicOrdinaryToLocallyConstant D).hom ≫ A₀ =
      (B V 4).map ((Q V).map m.inv) ≫ β ≫ jt ≫ ζ :=
    holomorphicLocallyConstantAbsoluteReadout D 4
  apply (cancel_mono ζ).mp
  have hInv : loc.inv ≫ ζ = j ≫ A₀ := by
    change ((j ≫ A₀) ≫ (complexBettiToLocallyConstant V 4).inv) ≫
      (complexBettiToLocallyConstant V 4).hom = j ≫ A₀
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change G.map ((Q W).map b.hom ≫ a) ≫ t ≫ loc.inv ≫ ζ =
    witnessNativeRegularClosedBetti ≫ jt ≫ ζ
  rw [hInv,G.map_comp,Category.assoc,reassoc_of% h₁,reassoc_of% h₃,h₂,Category.assoc]
  erw [reassoc_of% hn,h₄]
  change hw ≫ σ.app L ≫ (B V 4).map ((Q V).map m.hom) ≫ (B V 4).map ((Q V).map m.inv) ≫
    β ≫ jt ≫ ζ = hw ≫ σ.app L ≫ β ≫ jt ≫ ζ
  simp only [Category.assoc,← (B V 4).map_comp_assoc,← (Q V).map_comp,m.hom_inv_id,(Q V).map_id,(B V 4).map_id,
    Category.id_comp]

#print axioms witnessRegularSignedClosedResidueIso_readout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
