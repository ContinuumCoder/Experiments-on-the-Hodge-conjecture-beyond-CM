import MumfordUpstream.DerivedExactCohomologyFunctor

/-! # Cohomology of a given cochain map into an exact direct image -/

namespace MumfordUpstream.DerivedExplicitCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedExactCohomologyOnComplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] := DerivedCategory.Plus.Q (C := A)
private abbrev H (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] := DerivedCategory.Plus.homologyFunctor A
private abbrev e (X : CochainComplex.Plus D) (n : ℤ) := (DerivedCategory.homologyFunctorFactors D n).app X.obj

/-- A geometric cochain map into an exact direct image induces the canonical
map on the cohomology sheaves of the actual localized complexes. -/
theorem derivedExplicitImage_cohomology {A : CochainComplex.Plus D} {B : CochainComplex.Plus C}
    (f : A ⟶ F.mapCochainComplexPlus.obj B) (n : ℤ) :
    let u := F.rightDerivedFunctorPlusUnit.app B
    let p := (derivedExactCohomologyNatIso F n).hom.app ((Q C).obj B)
    let b := (DerivedCategory.homologyFunctorFactors C n).app B.obj
    (H D n).map ((Q D).map f ≫ u) ≫ p ≫ F.map b.hom =
      (e A n).hom ≫ homologyMap f.hom n ≫ ((B.obj.sc n).mapHomologyIso F).hom := by
  let u := F.rightDerivedFunctorPlusUnit.app B
  let p := (derivedExactCohomologyNatIso F n).hom.app ((Q C).obj B)
  let b := (DerivedCategory.homologyFunctorFactors C n).app B.obj
  let c := e (F.mapCochainComplexPlus.obj B) n
  let a := e A n
  let m := (B.obj.sc n).mapHomologyIso F
  let J := H D n
  let : IsIso u := isIso_rightDerivedUnit_of_exact F B
  have hp : p = (J.map (inv u) ≫ c.hom ≫ m.hom) ≫ F.map b.inv :=
    derivedExactCohomologyNatIso_hom_app_complex F B n
  have h : J.map u ≫ p ≫ F.map b.hom = c.hom ≫ m.hom := by
    rw [hp]
    have h₁ : J.map u ≫ J.map (inv u) = 𝟙 _ := by rw [← J.map_comp, IsIso.hom_inv_id, J.map_id]
    have h₂ : F.map b.inv ≫ F.map b.hom = 𝟙 _ := by rw [← F.map_comp, b.inv_hom_id, F.map_id]
    simp only [Category.assoc, reassoc_of% h₁, h₂]
    exact congrArg (c.hom ≫ ·) (Category.comp_id m.hom)
  have hf : J.map ((Q D).map f) ≫ c.hom = a.hom ≫ homologyMap f.hom n :=
    (DerivedCategory.homologyFunctorFactors D n).hom.naturality f.hom
  change J.map ((Q D).map f ≫ u) ≫ p ≫ F.map b.hom = a.hom ≫ homologyMap f.hom n ≫ m.hom
  rw [J.map_comp, Category.assoc, h, ← Category.assoc, hf, Category.assoc]

#print axioms derivedExplicitImage_cohomology

end

end MumfordUpstream.DerivedExplicitCohomology
