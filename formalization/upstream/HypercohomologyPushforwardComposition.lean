import MumfordUpstream.DerivedSectionsComposition
import MumfordUpstream.LastTermHypercohomologyPushforward

/-! Cochain maps into successive direct images realize the composite
of their individual hypercohomology maps. -/

namespace MumfordUpstream.LastTermHypercohomologyPushforward

open CategoryTheory
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedPushforwardCoefficient

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

variable {A B C V : Type*} [Category A] [Category B] [Category C] [Category V]
  [Abelian A] [Abelian B] [Abelian C] [Abelian V]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory V]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (P : A ⥤ B) (Q : B ⥤ C) (R : A ⥤ C) (F : C ⥤ V) (G : B ⥤ V) (H : A ⥤ V)
  [P.Additive] [Q.Additive] [R.Additive] [F.Additive] [G.Additive] [H.Additive]
  [P.PreservesInjectiveObjects] [Q.PreservesInjectiveObjects] [R.PreservesInjectiveObjects]
  (a : P ⋙ Q ≅ R) (b : Q ⋙ F ≅ G) (c : P ⋙ G ≅ H) (d : R ⋙ F ≅ H)

private abbrev q (D : Type*) [Category D] [Abelian D] [HasDerivedCategory D] :=
  DerivedCategory.Plus.Q (C := D)

theorem hypercohomologyAlongPushforward_comp
    (h : ∀ x, F.map (a.hom.app x) ≫ d.hom.app x = b.hom.app (P.obj x) ≫ c.hom.app x)
    (n : ℤ) {K : CochainComplex.Plus C} {L : CochainComplex.Plus B} {M : CochainComplex.Plus A}
    (x : K ⟶ Q.mapCochainComplexPlus.obj L) (y : L ⟶ P.mapCochainComplexPlus.obj M) :
    hypercohomologyAlongPushforward R F H d n
        (x ≫ Q.mapCochainComplexPlus.map y ≫ (mapCochainComplexPlusCompNatIso P Q a).hom.app M) =
    hypercohomologyAlongPushforward Q F G b n x ≫
      hypercohomologyAlongPushforward P G H c n y := by
  let RF := F.rightDerivedFunctorPlus
  let RG := G.rightDerivedFunctorPlus
  let RP := P.rightDerivedFunctorPlus
  let RQ := Q.rightDerivedFunctorPlus
  let u := P.rightDerivedFunctorPlusUnit
  let v := Q.rightDerivedFunctorPlusUnit
  let w := R.rightDerivedFunctorPlusUnit
  let a' := (derivedPushSectionsIso P Q R a).hom
  let b' := (derivedPushSectionsIso Q F G b).hom
  let c' := (derivedPushSectionsIso P G H c).hom
  let d' := (derivedPushSectionsIso R F H d).hom
  let X := (q A).obj M
  let Y := (q B).obj L
  let α := (mapCochainComplexPlusCompNatIso P Q a).hom.app M
  let U := (q C).map x ≫ v.app L
  let Y' := (q B).map y ≫ u.app M
  let J := DerivedCategory.Plus.homologyFunctor V n
  have ha := derivedPushSectionsIso_unit P Q R a M
  have hb := v.naturality y
  have hc := derivedPushSectionsIso_composition P Q R F G H a b c d h X
  have hd : RF.map (RQ.map Y') ≫ b'.app (RP.obj X) = b'.app Y ≫ RG.map Y' := b'.naturality Y'
  change J.map (RF.map ((q C).map (x ≫ Q.mapCochainComplexPlus.map y ≫ α) ≫ w.app M) ≫ d'.app X) =
    J.map (RF.map U ≫ b'.app Y) ≫ J.map (RG.map Y' ≫ c'.app X)
  rw [← J.map_comp]
  apply congrArg J.map
  have hcochain : (q C).map (x ≫ Q.mapCochainComplexPlus.map y ≫ α) ≫ w.app M =
      U ≫ RQ.map Y' ≫ a'.app X := by
    simp only [Functor.map_comp,Category.assoc,U,Y']
    rw [← ha,reassoc_of% hb]
  rw [hcochain]
  simp only [RF.map_comp,Category.assoc]
  rw [hc,reassoc_of% hd]

#print axioms hypercohomologyAlongPushforward_comp

end
end MumfordUpstream.LastTermHypercohomologyPushforward
