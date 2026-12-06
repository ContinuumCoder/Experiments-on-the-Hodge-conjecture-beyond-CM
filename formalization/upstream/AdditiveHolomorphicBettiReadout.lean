import MumfordUpstream.CanonicalHolomorphicBettiRealization
import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import MumfordUpstream.HolomorphicBettiIntegrationNaturality

/-! The underlying additive hypercohomology of the holomorphic de Rham
complex has the same ordinary normalization on global forms. -/

namespace MumfordUpstream.AdditiveHolomorphicBettiReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open MumfordUpstream.DerivedExactCohomologyFunctor
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.{0} ℂ
private abbrev A := AddCommGrpCat.{0}
private abbrev UC : C ⥤ A := forget₂ _ _
private abbrev J (T : TopCat.{0}) := Opens.grothendieckTopology T
private abbrev S (T : TopCat.{0}) := TopCat.Sheaf C T
private abbrev S₀ (T : TopCat.{0}) := Sheaf (J T) A
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (J T) C
private abbrev Γ₀ (T : TopCat.{0}) := Sheaf.Γ (J T) A
private abbrev E := ComplexShape.embeddingUpIntGE 0

local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (S T) := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (S₀ T) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} A := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (J T) C).right_adjoint_additive
local instance (T : TopCat.{0}) : (Γ₀ T).Additive :=
  (constantSheafΓAdj (J T) A).right_adjoint_additive

variable (T : TopCat.{0}) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]

private abbrev K := Holomorphic.SheafComplex.sheafComplex F T

/-- The actual holomorphic complex, extended by zero in negative degrees. -/
def holomorphicPlus : CochainComplex.Plus (S T) := by
  refine ⟨(K T F).extend E,0,?_⟩
  apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
  intro i hi
  apply HomologicalComplex.isZero_extend_X
  intro n hn
  have h : (n : ℤ) = i := by simpa [E,ComplexShape.embeddingUpIntGE] using hn
  omega

abbrev additiveHolomorphicPlus := (complexSheafUnderlying T).mapCochainComplexPlus.obj (holomorphicPlus T F)

private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
private abbrev H₀ (n : ℕ) := DerivedCategory.Plus.homologyFunctor A (n : ℤ)
private abbrev Q (D : Type*) [Category D] [Abelian D] [HasDerivedCategory D] := DerivedCategory.Plus.Q (C := D)
private abbrev L := holomorphicPlus T F
private abbrev L₀ := additiveHolomorphicPlus T F
private abbrev W := (Γ T).mapCochainComplexPlus.obj (L T F)
private abbrev W₀ := (Γ₀ T).mapCochainComplexPlus.obj (L₀ T F)

variable [FiniteDimensional ℝ F] [MetrizableSpace T] [StronglyLocallyContractibleSpace T]

def additiveHolomorphicBettiIso (n : ℕ) :
    (H₀ n).obj ((Γ₀ T).rightDerivedFunctorPlus.obj ((Q (S₀ T)).obj (L₀ T F))) ≅
      UC.obj (Basic.singularCohomology (ModuleCat.of ℂ ℂ) T n) :=
  (complexUnderlyingHypercohomologyIso T (L T F) (n : ℤ)).symm ≪≫ UC.mapIso (holomorphicBettiIso T F n)

private abbrev ordinaryGlobalEdge (n : ℕ) :=
  homologyMap (holomorphicSheafSections T F) n ≫ (ΓCochainTopCohomologyIso T (K T F) n).inv

/-- Identify the ordinary holomorphic cochain class with its underlying
additive derived global sections, before applying the derived sections unit. -/
def holomorphicClassToAdditiveOrdinarySections (n : ℕ) :
    UC.obj ((Holomorphic.DeRhamComplex.complex F T).homology n) ⟶ (H₀ n).obj ((Q A).obj (W₀ T F)) :=
  let u := @asIso _ _ _ _ (UC.rightDerivedFunctorPlusUnit.app (W T F))
    (isIso_rightDerivedUnit_of_exact UC (W T F))
  UC.map (ordinaryGlobalEdge T F n) ≫ (derivedExactCohomologyNatIso UC (n : ℤ)).inv.app ((Q C).obj (W T F)) ≫
    (H₀ n).map (u.inv ≫ (Q A).map (complexUnderlyingGlobalCochainsIso T (L T F)).hom)

theorem holomorphicClassToAdditiveOrdinarySections_Betti (n : ℕ) :
    holomorphicClassToAdditiveOrdinarySections T F n ≫
      (H₀ n).map ((Γ₀ T).rightDerivedFunctorPlusUnit.app (L₀ T F)) ≫ (additiveHolomorphicBettiIso T F n).hom =
    UC.map (HolomorphicBettiIntegration.holomorphicCohomologyToBetti F T n) := by
  let B := (holomorphicBettiIso T F n).hom
  let e := complexUnderlyingHypercohomologyIso T (L T F) (n : ℤ)
  let τ := (H n).map ((Γ T).rightDerivedFunctorPlusUnit.app (L T F))
  let τ₀ := (H₀ n).map ((Γ₀ T).rightDerivedFunctorPlusUnit.app (L₀ T F))
  let g := ordinaryGlobalEdge T F n
  let w := holomorphicClassToAdditiveOrdinarySections T F n
  have hc : w ≫ τ₀ = UC.map g ≫ UC.map τ ≫ e.hom := by
    have h := complexUnderlyingHypercohomologyIso_unit T (L T F) (n : ℤ)
    dsimp only at h
    let u := @asIso _ _ _ _ (UC.rightDerivedFunctorPlusUnit.app (W T F))
      (isIso_rightDerivedUnit_of_exact UC (W T F))
    let k := (Q A).map (complexUnderlyingGlobalCochainsIso T (L T F)).hom
    let v := (Γ₀ T).rightDerivedFunctorPlusUnit.app (L₀ T F)
    let c := (derivedExactCohomologyNatIso UC (n : ℤ)).inv.app ((Q C).obj (W T F))
    change (UC.map g ≫ c ≫ (H₀ n).map (u.inv ≫ k)) ≫ (H₀ n).map v = _
    simp only [Category.assoc]
    rw [← (H₀ n).map_comp,Category.assoc]
    exact congrArg (UC.map g ≫ ·) h.symm
  have hi : g ≫ τ ≫ B = HolomorphicBettiIntegration.holomorphicCohomologyToBetti F T n := by
    have h := holomorphicBettiIso_unit T F n
    change τ ≫ B = _ at h
    change (homologyMap (holomorphicSheafSections T F) n ≫ (ΓCochainTopCohomologyIso T (K T F) n).inv) ≫
      τ ≫ B = _
    rw [Category.assoc,h,Iso.inv_hom_id_assoc]
    exact holomorphicSheafSections_integration T F n
  change w ≫ τ₀ ≫ e.inv ≫ UC.map B = _
  rw [← Category.assoc w τ₀,hc]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← UC.map_comp, ← UC.map_comp,hi]

#print axioms holomorphicClassToAdditiveOrdinarySections_Betti

end
end MumfordUpstream.AdditiveHolomorphicBettiReadout
