import MumfordUpstream.CubicGlobalPoleClass

/-! # The native global edge through a representative cochain -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.TwoTermHypercohomology Mumford.DerivedSingleUnit
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev D := ModuleCat.{0} ℂ
private abbrev F := ambientGlobalSections
private abbrev G := complementGlobalSections
private abbrev B := ambientDoublePoleFiveForms

local instance poleCochainClassAmbientDerived : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance poleCochainClassModuleDerived : HasDerivedCategory.{1} D := HasDerivedCategory.standard _
local instance poleCochainClassComplementDerived : HasDerivedCategory.{1} (TopCat.Sheaf D ((Opens.toTopCat ambientTop).obj ambientComplement)) :=
  HasDerivedCategory.standard _
local instance poleCochainClassFRightAdjoint : F.IsRightAdjoint := (constantSheafΓAdj (Opens.grothendieckTopology CompactAmbient) D).isRightAdjoint
local instance poleCochainClassFAdditive : F.Additive := Functor.additive_of_preserves_binary_products _
local instance poleCochainClassGRightAdjoint : G.IsRightAdjoint := (constantSheafΓAdj (Opens.grothendieckTopology ↥ambientComplement) D).isRightAdjoint
local instance poleCochainClassGAdditive : G.Additive := Functor.additive_of_preserves_binary_products _

/-- Degree-five global pole sections as closed cochains of the holomorphic
complex on the complement. -/
def ambientDoublePoleComplementCochain : single (F.obj B) 5 ⟶
    G.mapCochainComplexPlus.obj complementHolomorphicComplexPlus :=
  ((mapSingleIso F B 5).inv ≫ F.mapCochainComplexPlus.map (lastTermInclusion ambientPoleDifferential 5)) ≫
    ambientPoleToComplementGlobalCochains

theorem ambientGlobalDoublePoleToRelativeBetti_cochain_factorization :
    ambientGlobalDoublePoleToRelativeBetti =
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso D 5).app (F.obj B)).inv ≫
      (DerivedCategory.Plus.homologyFunctor D 5).map
        ((DerivedCategory.Plus.Q (C := D)).map ambientDoublePoleComplementCochain ≫
          G.rightDerivedFunctorPlusUnit.app complementHolomorphicComplexPlus) ≫
      (complementHolomorphicBettiIso 5).hom ≫
      relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 5 := by
  let H := DerivedCategory.Plus.homologyFunctor D 5
  let Q := DerivedCategory.Plus.Q (C := D)
  let g := lastTermInclusion ambientPoleDifferential 5
  let α := ((DerivedCategory.singleFunctorCompHomologyFunctorIso D 5).app (F.obj B)).inv
  let β := (mapSingleIso F B 5).inv ≫ F.mapCochainComplexPlus.map g
  let γ : F.mapCochainComplexPlus.obj (twoTerm ambientPoleDifferential 5) ⟶
      G.mapCochainComplexPlus.obj complementHolomorphicComplexPlus := ambientPoleToComplementGlobalCochains
  let u := F.rightDerivedFunctorPlusUnit.app ambientPoleComplex
  let v := G.rightDerivedFunctorPlusUnit.app complementHolomorphicComplexPlus
  let b := (complementHolomorphicBettiIso 5).hom ≫
    relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 5
  calc
    _ = lastTermGlobalSectionsMap F ambientPoleDifferential 5 ≫
        ambientPoleToComplementHypercohomology ≫ b := by
      simp only [ambientGlobalDoublePoleToRelativeBetti, ambientPoleToRelativeBetti,
        ambientPoleToComplementBetti, b, Category.assoc]
    _ = (α ≫ H.map (Q.map β) ≫ H.map u) ≫ ambientPoleToComplementHypercohomology ≫ b := by
      apply congrArg (fun h => h ≫ ambientPoleToComplementHypercohomology ≫ b)
      exact (lastTermGlobalSectionsMap_unit_factorization F ambientPoleDifferential 5).trans
        (singleLowestSectionsIso_comp_map F B 5 g)
    _ = α ≫ H.map (Q.map β) ≫ (H.map u ≫ ambientPoleToComplementHypercohomology) ≫ b := by
      simp only [Category.assoc]
    _ = α ≫ H.map (Q.map β) ≫ H.map (Q.map γ ≫ v) ≫ b := by
      exact congrArg (fun k => α ≫ H.map (Q.map β) ≫ k ≫ b)
        ambientPoleToComplementHypercohomology_unit
    _ = α ≫ H.map (Q.map ambientDoublePoleComplementCochain ≫ v) ≫ b := by
      have he : Q.map (β ≫ γ) ≫ v = Q.map β ≫ Q.map γ ≫ v := by
        rw [Q.map_comp, Category.assoc]
      change _ = α ≫ H.map (Q.map (β ≫ γ) ≫ v) ≫ b
      rw [he, H.map_comp (Q.map β) (Q.map γ ≫ v), Category.assoc]
    _ = _ := rfl

#print axioms ambientGlobalDoublePoleToRelativeBetti_cochain_factorization

end

end MumfordUpstream.CubicAmbientTopology
