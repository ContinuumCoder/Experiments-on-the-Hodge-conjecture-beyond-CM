import Mumford.SingleDegreeNormalization
import MumfordUpstream.DerivedExactCohomologyFunctor

/-! # A geometric pullback on a single cohomological degree is detected by its cohomology -/

namespace MumfordUpstream.PureDerivedPullback

open CategoryTheory CategoryTheory.Limits
open Mumford.SingleDegreeNormalization Mumford.CurveDerivedPushforward MumfordUpstream.DerivedExactCohomologyFunctor

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- Between pure degree-`n` complexes, cohomology detects equality of maps. -/
theorem pureDerived_hom_ext (n : ℤ) {A B : DerivedCategory.Plus C}
    [A.IsGE n] [A.IsLE n] [B.IsGE n] [B.IsLE n] {a b : A ⟶ B}
    (h : (DerivedCategory.Plus.homologyFunctor C n).map a = (DerivedCategory.Plus.homologyFunctor C n).map b) : a = b := by
  apply (cancel_mono (singleDegreeIso B n).hom).mp
  rw [singleDegreeIso_natural n a, singleDegreeIso_natural n b, h]

variable [EnoughInjectives C] (F : C ⥤ C) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private abbrev H := DerivedCategory.Plus.homologyFunctor C
private abbrev R := F.rightDerivedFunctorPlus
private abbrev χ (n : ℤ) := (derivedExactCohomologyNatIso F n).hom

/-- For pure complexes, identifications of their geometric deck morphisms on
cohomology give a commutative square already in the derived category. -/
theorem pureDerivedPullback_of_cohomology (n : ℤ) {A B : DerivedCategory.Plus C}
    [A.IsGE n] [A.IsLE n] [((R F).obj B).IsGE n] [((R F).obj B).IsLE n]
    (a : A ⟶ (R F).obj A) (b : B ⟶ (R F).obj B) (p : A ⟶ B)
    {T : C} (u : (H n).obj A ≅ T) (v : (H n).obj B ≅ T) (η : T ⟶ F.obj T)
    (ha : (H n).map a ≫ (χ F n).app A ≫ F.map u.hom = u.hom ≫ η)
    (hb : (H n).map b ≫ (χ F n).app B ≫ F.map v.hom = v.hom ≫ η)
    (hp : (H n).map p ≫ v.hom = u.hom) : p ≫ b = a ≫ (R F).map p := by
  apply pureDerived_hom_ext n
  let t := (χ F n).app B
  let k := (H n).map p
  let f := (H n).map a
  let g := (H n).map b
  let x := (H n).map ((R F).map p)
  have h : x ≫ t = (χ F n).app A ≫ F.map k := (χ F n).naturality p
  let : IsIso t := ((derivedExactCohomologyNatIso F n).app B).isIso_hom
  let : Mono (t ≫ F.map v.hom) := inferInstance
  apply (cancel_mono (t ≫ F.map v.hom)).mp
  rw [(H n).map_comp, (H n).map_comp]
  change (k ≫ g) ≫ t ≫ F.map v.hom = (f ≫ x) ≫ t ≫ F.map v.hom
  calc
    _ = k ≫ (g ≫ t ≫ F.map v.hom) := by simp only [Category.assoc]
    _ = u.hom ≫ η := by rw [hb, ← Category.assoc, hp]
    _ = f ≫ (χ F n).app A ≫ F.map (k ≫ v.hom) := by rw [hp, ha]
    _ = _ := by rw [F.map_comp, ← Category.assoc ((χ F n).app A), ← h]; simp only [Category.assoc]

#print axioms pureDerivedPullback_of_cohomology

end

end MumfordUpstream.PureDerivedPullback
