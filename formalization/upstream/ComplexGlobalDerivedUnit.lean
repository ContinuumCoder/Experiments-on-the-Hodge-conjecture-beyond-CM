import MumfordUpstream.ComplexSheafUnderlyingHypercohomology

/-! The global sections unit with complex coefficients is an
isomorphism on cohomology as soon as its underlying additive unit is. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev UC : C ⥤ B := forget₂ _ _
private abbrev Γ (X : TopCat.{0}) : S X ⥤ C := Sheaf.Γ (Opens.grothendieckTopology X) C
private abbrev Γ₀ (X : TopCat.{0}) : A X ⥤ B := Sheaf.Γ (Opens.grothendieckTopology X) B

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).right_adjoint_additive
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive

variable (X : TopCat.{0}) (K : CochainComplex.Plus (S X)) (n : ℤ)

theorem complexGlobalUnit_homology_isIso_of_additive_unit
    (h : IsIso ((Γ₀ X).rightDerivedFunctorPlusUnit.app ((complexSheafUnderlying X).mapCochainComplexPlus.obj K))) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C n).map ((Γ X).rightDerivedFunctorPlusUnit.app K)) := by
  let H := DerivedCategory.Plus.homologyFunctor C n
  let H₀ := DerivedCategory.Plus.homologyFunctor B n
  let v := (Γ X).rightDerivedFunctorPlusUnit.app K
  let K₀ := (complexSheafUnderlying X).mapCochainComplexPlus.obj K
  let e := complexUnderlyingHypercohomologyIso X K n
  let W := (Γ X).mapCochainComplexPlus.obj K
  let Q := DerivedCategory.Plus.Q (C := C)
  let Q₀ := DerivedCategory.Plus.Q (C := B)
  let u := @asIso _ _ _ _ (UC.rightDerivedFunctorPlusUnit.app W) (isIso_rightDerivedUnit_of_exact UC W)
  let a := (derivedExactCohomologyNatIso UC n).inv.app (Q.obj W)
  let b := Q₀.map (complexUnderlyingGlobalCochainsIso X K).hom
  let c := (Γ₀ X).rightDerivedFunctorPlusUnit.app K₀
  let : IsIso c := h
  let : IsIso b := Functor.map_isIso Q₀ (complexUnderlyingGlobalCochainsIso X K).hom
  have h₀ : UC.map (H.map v) ≫ e.hom = a ≫ H₀.map (u.inv ≫ b ≫ c) :=
    complexUnderlyingHypercohomologyIso_unit X K n
  have hb : IsIso (UC.map (H.map v) ≫ e.hom) := by
    rw [h₀]
    infer_instance
  let : IsIso (UC.map (H.map v) ≫ e.hom) := hb
  let : IsIso (UC.map (H.map v)) := IsIso.of_isIso_comp_right (UC.map (H.map v)) e.hom
  exact (ConcreteCategory.isIso_iff_bijective (H.map v)).mpr
    (ConcreteCategory.bijective_of_isIso (UC.map (H.map v)))

#print axioms complexGlobalUnit_homology_isIso_of_additive_unit

end
end MumfordUpstream
