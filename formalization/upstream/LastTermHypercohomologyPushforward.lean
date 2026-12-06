import MumfordUpstream.DerivedPushforwardCoefficient
import Mumford.TwoTermHypercohomology

/-! A representative in the last term is evaluated by the degreewise
global cochain map, followed by the derived sections unit. -/

namespace MumfordUpstream.LastTermHypercohomologyPushforward

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
open Mumford.DerivedSingleUnit Mumford.DeligneIntersectionComplex Mumford.TwoTermHypercohomology
open MumfordUpstream.DerivedPushforwardCoefficient

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable {C D V : Type*} [Category C] [Category D] [Category V]
  [Abelian C] [Abelian D] [Abelian V]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory V]
  [EnoughInjectives C] [EnoughInjectives D]

variable (P : D ⥤ C) (F : C ⥤ V) (G : D ⥤ V)
  [P.Additive] [F.Additive] [G.Additive] [P.PreservesInjectiveObjects]
  (e : P ⋙ F ≅ G)

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] :=
  DerivedCategory.Plus.Q (C := A)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor V n

/-- The canonical map to target hypercohomology induced by a cochain map
into termwise pushforward. -/
def hypercohomologyAlongPushforward (n : ℤ) {K : CochainComplex.Plus C}
    {L : CochainComplex.Plus D} (b : K ⟶ P.mapCochainComplexPlus.obj L) :=
  (H n).map (F.rightDerivedFunctorPlus.map
    ((Q C).map b ≫ P.rightDerivedFunctorPlusUnit.app L) ≫
    (derivedPushSectionsIso P F G e).hom.app ((Q D).obj L))

/-- The map on ordinary global cochains underlying the derived map. -/
def globalCochainAlongPushforward {K : CochainComplex.Plus C} {L : CochainComplex.Plus D}
    (b : K ⟶ P.mapCochainComplexPlus.obj L) :
    F.mapCochainComplexPlus.obj K ⟶ G.mapCochainComplexPlus.obj L :=
  F.mapCochainComplexPlus.map b ≫ (mapCochainComplexPlusCompNatIso P F e).hom.app L

theorem globalCochainAlongPushforward_single_f (B : C) (n : ℤ) {L : CochainComplex.Plus D}
    (b : single B n ⟶ P.mapCochainComplexPlus.obj L) (m : B ⟶ P.obj (L.obj.X n))
    (hm : b.hom.f n = (singleObjXSelf (.up ℤ) n B).hom ≫ m) :
    (singleObjXSelf (.up ℤ) n (F.obj B)).inv ≫
      ((mapSingleIso F B n).inv ≫ globalCochainAlongPushforward P F G e b).hom.f n =
    F.map m ≫ e.hom.app (L.obj.X n) := by
  let α := (singleObjXSelf (.up ℤ) n (F.obj B))
  let β := (singleObjXSelf (.up ℤ) n B)
  let w := (mapCochainComplexPlusCompNatIso P F e).hom.app L
  have h₁ : (mapSingleIso F B n).inv.hom.f n = α.hom ≫ F.map β.inv :=
    singleMapHomologicalComplex_inv_app_self F (.up ℤ) n B
  have h₂ : w.hom.f n = e.hom.app (L.obj.X n) :=
    mapCochainComplexPlusCompNatIso_hom_f P F e L n
  change α.inv ≫ (mapSingleIso F B n).inv.hom.f n ≫ (F.map (b.hom.f n) ≫ w.hom.f n) = _
  rw [h₁,h₂,hm]
  simp only [Category.assoc,Functor.map_comp,Iso.inv_hom_id_assoc]
  rw [← F.map_comp_assoc,β.inv_hom_id,F.map_id,Category.id_comp]

#print axioms globalCochainAlongPushforward_single_f

theorem hypercohomologyAlongPushforward_unit (n : ℤ) {K : CochainComplex.Plus C}
    {L : CochainComplex.Plus D} (b : K ⟶ P.mapCochainComplexPlus.obj L) :
    (H n).map (F.rightDerivedFunctorPlusUnit.app K) ≫ hypercohomologyAlongPushforward P F G e n b =
    (H n).map ((Q V).map (globalCochainAlongPushforward P F G e b) ≫
      G.rightDerivedFunctorPlusUnit.app L) := by
  let u := F.rightDerivedFunctorPlusUnit.app K
  let a := F.mapCochainComplexPlus.map b
  let R := F.rightDerivedFunctorPlus
  let v := F.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj L)
  let w := P.rightDerivedFunctorPlusUnit.app L
  let j := (derivedPushSectionsIso P F G e).hom.app ((Q D).obj L)
  let β := (mapCochainComplexPlusCompNatIso P F e).hom.app L
  have hb : u ≫ R.map ((Q C).map b) = (Q V).map a ≫ v :=
    (F.rightDerivedFunctorPlusUnit.naturality b).symm
  rw [hypercohomologyAlongPushforward, ← (H n).map_comp]
  apply congrArg (H n).map
  change u ≫ R.map ((Q C).map b ≫ w) ≫ j =
    (Q V).map (a ≫ β) ≫ G.rightDerivedFunctorPlusUnit.app L
  rw [R.map_comp]
  calc
    _ = (u ≫ R.map ((Q C).map b)) ≫ R.map w ≫ j := by simp only [Category.assoc]
    _ = (Q V).map a ≫ v ≫ R.map w ≫ j := by rw [hb, Category.assoc]
    _ = _ := by rw [derivedPushSectionsIso_unit P F G e L, (Q V).map_comp, Category.assoc]

variable [PreservesFiniteLimits F]

/-- Realizing a class represented by a global section of the last term
only requires the corresponding ordinary global cochain. -/
theorem lastTermGlobalSectionsMap_alongPushforward {A B : C} (d : A ⟶ B) (n : ℤ)
    {L : CochainComplex.Plus D} (b : twoTerm d n ⟶ P.mapCochainComplexPlus.obj L) :
    lastTermGlobalSectionsMap F d n ≫ hypercohomologyAlongPushforward P F G e n b =
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso V n).app (F.obj B)).inv ≫
      (H n).map ((Q V).map ((mapSingleIso F B n).inv ≫
        globalCochainAlongPushforward P F G e (lastTermInclusion d n ≫ b))) ≫
      (H n).map (G.rightDerivedFunctorPlusUnit.app L) := by
  let K := twoTerm d n
  let j := lastTermInclusion d n
  let a := ((DerivedCategory.singleFunctorCompHomologyFunctorIso V n).app (F.obj B)).inv
  let t := (mapSingleIso F B n).inv
  let c := F.mapCochainComplexPlus.map j
  let g := globalCochainAlongPushforward P F G e b
  let u := (H n).map (F.rightDerivedFunctorPlusUnit.app K)
  let v := G.rightDerivedFunctorPlusUnit.app L
  let m := hypercohomologyAlongPushforward P F G e n b
  have hd : lastTermGlobalSectionsMap F d n = a ≫ (H n).map ((Q V).map (t ≫ c)) ≫ u :=
    (lastTermGlobalSectionsMap_unit_factorization F d n).trans (singleLowestSectionsIso_comp_map F B n j)
  have hm : u ≫ m = (H n).map ((Q V).map g ≫ v) := hypercohomologyAlongPushforward_unit P F G e n b
  have hg : c ≫ g = globalCochainAlongPushforward P F G e (j ≫ b) := by
    dsimp only [c,g,globalCochainAlongPushforward]
    rw [Functor.map_comp,Category.assoc]
  change lastTermGlobalSectionsMap F d n ≫ m = _
  rw [hd]
  calc
    _ = a ≫ (H n).map ((Q V).map (t ≫ c)) ≫ u ≫ m := by simp only [Category.assoc]
    _ = a ≫ (H n).map ((Q V).map (t ≫ c)) ≫ (H n).map ((Q V).map g ≫ v) := by rw [hm]
    _ = a ≫ (H n).map ((Q V).map ((t ≫ c) ≫ g)) ≫ (H n).map v := by
      rw [← (H n).map_comp, ← Category.assoc, ← (Q V).map_comp, (H n).map_comp]
    _ = _ := by rw [Category.assoc t c g,hg]

#print axioms hypercohomologyAlongPushforward_unit
#print axioms lastTermGlobalSectionsMap_alongPushforward

end
end MumfordUpstream.LastTermHypercohomologyPushforward
