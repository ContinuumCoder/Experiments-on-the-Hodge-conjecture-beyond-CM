import MumfordUpstream.CubicWitnessResidueLocallyConstantReadout
import MumfordUpstream.AdditiveDerivedGammaEvaluation

/-! A signed residue of the regular logarithmic complex, read on the
closed constant coefficient line in derived global sections. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open MumfordUpstream.ClosedGlobalTopNaturality MumfordUpstream.AdditiveDerivedGammaEvaluation
open MumfordUpstream.ClosedLocallyConstantBettiReadout
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Sheaf
open scoped Manifold ContDiff

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ' (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f

local instance compactResidueGammaGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance compactResidueGammaSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance compactResidueGammaSections (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance compactResidueGammaTopSections (X : TopCat.{0}) : (Γ' X).Additive := ⟨by intros; rfl⟩

private abbrev D := witnessOriginalRegularOver
private abbrev V := schemeComplexPointsFunctor.obj D
private abbrev W := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev E := RegularSmoothness.NativeModel D
private abbrev i : V ⟶ W := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev hi : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion
private abbrev Q := DerivedCategory.Plus.Q (C := A W)
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 5
private abbrev G := (Γ W).rightDerivedFunctorPlus ⋙ H
private abbrev G' := (Γ' W).rightDerivedFunctorPlus ⋙ H
private abbrev K := positiveComplex witnessRegularAnalyticClosedCochains

local instance compactResidueGammaChart : ChartedSpace E V :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints D))
local instance compactResidueGammaManifold : IsManifold 𝓘(ℂ,E) ∞ V :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints D))
local instance compactResidueGammaFinite : FiniteDimensional ℝ E := inferInstanceAs (FiniteDimensional ℝ (Fin _ → ℂ))
local instance compactResidueGammaContractible : StronglyLocallyContractibleSpace V :=
  stronglyLocallyContractibleSpace_of_chartedSpace E V
local instance compactResidueGammaMetric : MetrizableSpace V := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace

private abbrev α := Functor.whiskerRight (derivedGammaEvaluationIso W).hom H
private abbrev φ := witnessRegularSignedClosedResidueIso.hom
private abbrev β := witnessNativeRegularClosedBetti
private abbrev b := closedComplexLocallyConstantBetti i hi 1 4
private abbrev j := UC.map (homologyMap
  (Functor.singularPullback (ModuleCat.of ℂ ℂ) (Opens.inclusionTopIso V).hom) 4)

private theorem appendReadout {C : Type*} [Category C] {A B D E F : C}
    (p : A ⟶ B) (q : B ⟶ D) (e : F ≅ D) (s : A ⟶ E) (t : E ⟶ F)
    (h : p ≫ q ≫ e.inv = s ≫ t) : p ≫ q = s ≫ t ≫ e.hom := by
  apply (cancel_mono e.inv).mp
  have hr : (s ≫ t ≫ e.hom) ≫ e.inv = s ≫ t := by
    simp only [Category.assoc,e.hom_inv_id,Category.comp_id]
  exact ((Category.assoc p q e.inv).trans h).trans hr.symm

theorem witnessRegularResidueDerivedGamma_map {N : CochainComplex.Plus (A W)} (ρ : N ⟶ K⟦(-1 : ℤ)⟧) :
    α.app (Q.obj N) ≫ G'.map (Q.map ρ ≫ φ) =
      G.map (Q.map ρ) ≫ β ≫ j ≫ b.hom := by
  have h := appendReadout (G.map φ) (α.app _) b β j witnessRegularSignedClosedResidueIso_readout
  calc
    _ = G.map (Q.map ρ ≫ φ) ≫ α.app _ := (α.naturality (Q.map ρ ≫ φ)).symm
    _ = _ := by rw [G.map_comp,Category.assoc,h]

set_option linter.defProp false in
def witnessRegularResidueDerivedGamma_apply {N : CochainComplex.Plus (A W)} (ρ : N ⟶ K⟦(-1 : ℤ)⟧)
    (w : G.obj (Q.obj N)) :=
  ConcreteCategory.congr_hom (witnessRegularResidueDerivedGamma_map ρ) w

private abbrev targetOf {X Y : Ab} (_ : X ⟶ Y) := Y

theorem witnessRegularResidueDerivedGamma_of_closedReadout
    {N : CochainComplex.Plus (A W)} (ρ : N ⟶ K⟦(-1 : ℤ)⟧)
    (w : G.obj (Q.obj N)) (z : targetOf β) (hβ : β (G.map (Q.map ρ) w) = z) :
    G'.map (Q.map ρ ≫ φ) (α.app (Q.obj N) w) = b.hom (j z) :=
  (witnessRegularResidueDerivedGamma_apply ρ w).trans (congrArg (fun x => b.hom (j x)) hβ)

#print axioms witnessRegularResidueDerivedGamma_map
#print axioms witnessRegularResidueDerivedGamma_of_closedReadout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
