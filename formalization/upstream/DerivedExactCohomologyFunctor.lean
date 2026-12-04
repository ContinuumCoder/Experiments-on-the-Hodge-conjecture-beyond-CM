import MumfordUpstream.DerivedExactCohomologyOnComplex
import Mathlib.CategoryTheory.Localization.Predicate

/-! # The normalized exact derived cohomology comparison is natural on the derived category -/

namespace MumfordUpstream.DerivedExactCohomologyFunctor

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.DerivedExactCohomologyOnComplex

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact direct image commutes naturally with all cohomology functors after
derivation, retaining its canonical comparison on cochain models. -/
def derivedExactCohomologyNatIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F := by
  let T := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n
  let S := DerivedCategory.Plus.homologyFunctor C n ⋙ F
  let Q := DerivedCategory.Plus.Q (C := C)
  let W := CochainComplex.Plus.quasiIso C
  let R := DerivedCategory.homologyFunctorFactors C n
  let c (K : CochainComplex.Plus C) := derivedExactCohomologyOnComplexIso F K n
  let e : Q ⋙ T ≅ Q ⋙ S := NatIso.ofComponents
    (fun K => c K ≪≫ F.mapIso (R.app K.obj).symm) (by
      intro K L a
      let p := (Q ⋙ T).map a
      let q := homologyMap a.hom n
      let r := (DerivedCategory.Plus.homologyFunctor C n).map (Q.map a)
      let g := (R.app K.obj).inv
      let h := (R.app L.obj).inv
      have h₁ : p ≫ (c L).hom = (c K).hom ≫ F.map q :=
        derivedExactCohomologyOnComplexIso_naturality F a n
      have h₂ : F.map q ≫ F.map h = F.map g ≫ F.map r :=
        (F.map_comp _ _).symm.trans ((congrArg F.map (R.inv.naturality a.hom)).trans (F.map_comp _ _))
      change p ≫ ((c L).hom ≫ F.map h) = ((c K).hom ≫ F.map g) ≫ F.map r
      rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc])
  exact Localization.liftNatIso Q W (Q ⋙ T) (Q ⋙ S) T S e

/-- The natural derived comparison retains the specified cochain normalization
on the localization of a bounded-below complex. -/
theorem derivedExactCohomologyNatIso_hom_app_complex (K : CochainComplex.Plus C) (n : ℤ) :
    (derivedExactCohomologyNatIso F n).hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      (derivedExactCohomologyOnComplexIso F K n).hom ≫
        F.map ((DerivedCategory.homologyFunctorFactors C n).app K.obj).inv := by
  unfold derivedExactCohomologyNatIso
  simp only [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  change 𝟙 _ ≫
      ((derivedExactCohomologyOnComplexIso F K n).hom ≫
        F.map ((DerivedCategory.homologyFunctorFactors C n).app K.obj).inv) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

#print axioms derivedExactCohomologyNatIso
#print axioms derivedExactCohomologyNatIso_hom_app_complex

end

end MumfordUpstream.DerivedExactCohomologyFunctor
