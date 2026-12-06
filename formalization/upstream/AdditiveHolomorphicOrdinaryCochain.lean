import MumfordUpstream.AdditiveHolomorphicBettiReadout
import MumfordUpstream.DerivedExactCochainReadout

/-! Compute the canonical additive ordinary class by the cochain map
on global sections, retaining the original coefficient of the form. -/

namespace MumfordUpstream.AdditiveHolomorphicBettiReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open MumfordUpstream.DerivedExactCochainReadout MumfordUpstream.DerivedExactCohomologyFunctor
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.{0} ℂ
private abbrev A := AddCommGrpCat.{0}
private abbrev UC : C ⥤ A := forget₂ _ _
private abbrev S (T : TopCat.{0}) := TopCat.Sheaf C T
private abbrev S₀ (T : TopCat.{0}) := Sheaf (Opens.grothendieckTopology T) A
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) C
private abbrev Γ₀ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) A
private abbrev E := ComplexShape.embeddingUpIntGE 0

local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (S T) := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (S₀ T) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} A := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) C).right_adjoint_additive
local instance (T : TopCat.{0}) : (Γ₀ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) A).right_adjoint_additive

variable (T : TopCat.{0}) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [ChartedSpace F T] [IsManifold 𝓘(ℂ, F) ∞ T]
  [FiniteDimensional ℝ F] [MetrizableSpace T] [StronglyLocallyContractibleSpace T]

private abbrev K := Holomorphic.SheafComplex.sheafComplex F T
private abbrev L := holomorphicPlus T F
private abbrev L₀ := additiveHolomorphicPlus T F
private abbrev W := (Γ T).mapCochainComplexPlus.obj (L T F)
private abbrev W₀ := (Γ₀ T).mapCochainComplexPlus.obj (L₀ T F)
private abbrev G := Holomorphic.DeRhamComplex.complex F T
private abbrev e := complexUnderlyingGlobalCochainsIso T (L T F)
private abbrev v := ΓCochainTopIso T (K T F)
private abbrev s := holomorphicSheafSections T F

def holomorphicGlobalCochainSections :
    (G T F).extend E ⟶ (W T F).obj :=
  extendMap (s T F) E ≫ (v T F).inv

def holomorphicGlobalAdditiveCochainSections :
    (UC.mapHomologicalComplex (.up ℤ)).obj ((G T F).extend E) ⟶ (W₀ T F).obj :=
  (UC.mapHomologicalComplex (.up ℤ)).map (holomorphicGlobalCochainSections T F) ≫ (e T F).hom.hom

private abbrev nAt (G₀ : CochainComplex C ℕ) (n : ℕ) :=
  G₀.extendHomologyIso E (show E.f n = (n : ℤ) by simp [E])

theorem holomorphicClassToAdditiveOrdinarySections_homology (n : ℕ) :
    holomorphicClassToAdditiveOrdinarySections T F n ≫
      (DerivedCategory.homologyFunctorFactors A (n : ℤ)).hom.app (W₀ T F).obj =
    UC.map (nAt (G T F) n).inv ≫ ((((G T F).extend E).sc (n : ℤ)).mapHomologyIso UC).inv ≫
      homologyMap (holomorphicGlobalAdditiveCochainSections T F) (n : ℤ) := by
  let Q := DerivedCategory.Plus.Q (C := A)
  let H := DerivedCategory.Plus.homologyFunctor A (n : ℤ)
  let A₀ := (UC.mapCochainComplexPlus.obj (W T F)).obj
  let d := (DerivedCategory.homologyFunctorFactors A (n : ℤ)).hom
  let u := @asIso _ _ _ _ (UC.rightDerivedFunctorPlusUnit.app (W T F))
    (isIso_rightDerivedUnit_of_exact UC (W T F))
  let c := (derivedExactCohomologyNatIso UC (n : ℤ)).inv.app (DerivedCategory.Plus.Q.obj (W T F))
  let a := (DerivedCategory.homologyFunctorFactors C (n : ℤ)).app (W T F).obj
  let b := ΓCochainTopCohomologyIso T (K T F) n
  let w := (e T F).hom
  have hw : H.map (Q.map w) ≫ d.app (W₀ T F).obj = d.app A₀ ≫ homologyMap w.hom (n : ℤ) :=
    d.naturality w.hom
  have hc : c ≫ H.map u.inv ≫ d.app A₀ = UC.map a.hom ≫ ((((W T F).obj).sc (n : ℤ)).mapHomologyIso UC).inv :=
    derivedExactCohomologyNatIso_inv_cochain UC (W T F) (n : ℤ)
  have hg : (homologyMap (s T F) n ≫ b.inv) ≫ a.hom =
      (nAt (G T F) n).inv ≫ homologyMap (holomorphicGlobalCochainSections T F) (n : ℤ) := by
    let I := HomologicalComplex.homologyFunctor C (.up ℤ) (n : ℤ)
    let B := ((FlasqueBiproduct.sections (⊤ : Opens T)).mapHomologicalComplex (.up ℕ)).obj (K T F)
    let j : B.extend E ⟶ (W T F).obj := (v T F).inv
    let k : (G T F).extend E ⟶ B.extend E := extendMap (s T F) E
    have h := extendHomologyIso_hom_naturality (s T F) E (show E.f n = (n : ℤ) by simp [E])
    change I.map k ≫ (nAt B n).hom = (nAt (G T F) n).hom ≫ homologyMap (s T F) n at h
    have h' : (nAt (G T F) n).inv ≫ I.map k = homologyMap (s T F) n ≫ (nAt B n).inv := by
      apply (cancel_mono (nAt B n).hom).mp
      rw [Category.assoc,Category.assoc,h,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
    change (homologyMap (s T F) n ≫ ((nAt B n).inv ≫ I.map j ≫ a.inv)) ≫ a.hom =
      (nAt (G T F) n).inv ≫ I.map (k ≫ j)
    rw [I.map_comp]
    simp only [Category.assoc]
    calc
      _ = homologyMap (s T F) n ≫ (nAt B n).inv ≫ I.map j := by
        exact congrArg (fun m => homologyMap (s T F) n ≫ (nAt B n).inv ≫ m)
          ((congrArg (I.map j ≫ ·) a.inv_hom_id).trans (Category.comp_id (I.map j)))
      _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ I.map j) h'.symm).trans (Category.assoc _ _ _))
  have hm := ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor C (.up ℤ) (n : ℤ)).map (holomorphicGlobalCochainSections T F)) UC
  change UC.map (homologyMap (holomorphicGlobalCochainSections T F) (n : ℤ)) ≫
      ((((W T F).obj).sc (n : ℤ)).mapHomologyIso UC).inv =
    ((((G T F).extend E).sc (n : ℤ)).mapHomologyIso UC).inv ≫
      homologyMap ((UC.mapHomologicalComplex (.up ℤ)).map (holomorphicGlobalCochainSections T F)) (n : ℤ) at hm
  change (UC.map (homologyMap (s T F) n ≫ b.inv) ≫ c ≫ H.map (u.inv ≫ Q.map w)) ≫
    d.app (W₀ T F).obj = _
  rw [H.map_comp]
  simp only [Category.assoc]
  rw [hw,reassoc_of% hc]
  have hp : UC.map (homologyMap (s T F) n ≫ b.inv) ≫ UC.map a.hom =
      UC.map (nAt (G T F) n).inv ≫ UC.map (homologyMap (holomorphicGlobalCochainSections T F) (n : ℤ)) := by
    calc
      _ = UC.map ((homologyMap (s T F) n ≫ b.inv) ≫ a.hom) := (UC.map_comp _ _).symm
      _ = _ := (congrArg UC.map hg).trans (UC.map_comp _ _)
  rw [reassoc_of% hp]
  simp only [holomorphicGlobalAdditiveCochainSections,homologyMap_comp]
  rw [reassoc_of% hm]

#print axioms holomorphicClassToAdditiveOrdinarySections_homology

end
end MumfordUpstream.AdditiveHolomorphicBettiReadout
