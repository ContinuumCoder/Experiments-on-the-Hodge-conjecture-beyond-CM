import OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs

/-! The image of a local cohomology class detects a morphism of
cohomology sheaves if the class survives every smaller neighborhood. -/

namespace MumfordUpstream.SectionCohomologyStalkNonvanishing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex TopCat.Presheaf
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Sheaf.CohomologyStalkIs.TopCat
open OAI.AlgebraicTopology.Sheaf.CohomologyStalkVanishing.TopCat

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C (X : TopCat.{0}) := CochainComplex (X.Sheaf Ab) ℤ
private abbrev F (X : TopCat.{0}) := (TopCat.Sheaf.forget Ab X).mapHomologicalComplex (.up ℤ)
private abbrev E (X : TopCat.{0}) := HomologySection.Singular.additiveSheafStalkFunctor X
private abbrev P (X : TopCat.{0}) := sectionCohomologyPresheaf X
private abbrev T (X : TopCat.{0}) (x : X) := stalkFunctor Ab x

private theorem sectionCohomologyPresheafStalkIso_natural {X : TopCat.{0}}
    {K L : C X} (m : K ⟶ L) (n : ℤ) (x : X) :
    (T X x).map (homologyMap ((F X).map m) n) ≫
      (sectionCohomologyPresheafStalkIso X L n x).hom =
    (sectionCohomologyPresheafStalkIso X K n x).hom ≫ (E X x).map (homologyMap m n) := by
  let A := HomologySection.Singular.additivePresheafStalkFunctor X x
  let B := E X x
  let : PreservesFiniteLimits A := HomologySection.Singular.additivePresheafStalkFunctor_preservesFiniteLimits X x
  let : PreservesFiniteColimits A := HomologySection.Singular.additivePresheafStalkFunctor_preservesFiniteColimits X x
  let a := ((F X).obj K).sc n
  let b := ((F X).obj L).sc n
  let k := (shortComplexFunctor _ _ n).map ((F X).map m)
  let l := (shortComplexFunctor _ _ n).map m
  have h₁ := ShortComplex.mapHomologyIso_inv_naturality k A
  have h₂ : ShortComplex.homologyMap (A.mapShortComplex.map k) ≫ ((L.sc n).mapHomologyIso B).hom =
      ((K.sc n).mapHomologyIso B).hom ≫ B.map (ShortComplex.homologyMap l) :=
    ShortComplex.mapHomologyIso_hom_naturality l B
  change A.map (ShortComplex.homologyMap k) ≫ (b.mapHomologyIso A).inv ≫ ((L.sc n).mapHomologyIso B).hom =
    ((a.mapHomologyIso A).inv ≫ ((K.sc n).mapHomologyIso B).hom) ≫ B.map (ShortComplex.homologyMap l)
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- A section can be tested for nonvanishing before sheafification.
Only the restrictions to neighborhoods of its chosen point enter. -/
theorem homologyMap_ne_zero_of_local_class {X : TopCat.{0}}
    {K L : C X} (m : K ⟶ L) (n : ℤ) (x : X) (U : Opens X) (hx : x ∈ U)
    (u : (P X K n).obj (op U))
    (hu : ∀ (V : Opens X) (_ : x ∈ V) (i : V ⟶ U),
      (P X L n).map i.op ((homologyMap ((F X).map m) n).app (op U) u) ≠ 0) :
    homologyMap m n ≠ 0 := by
  intro hm
  let p := homologyMap ((F X).map m) n
  let v := p.app (op U) u
  let a := (P X K n).germ U x hx
  let b := (P X L n).germ U x hx
  let e := (sectionCohomologyPresheafStalkIso X L n x).hom
  have hg := ConcreteCategory.congr_hom (stalkFunctor_map_germ U x hx p) u
  have hcomp : (T X x).map p ≫ e = 0 := by
    rw [sectionCohomologyPresheafStalkIso_natural, hm, Functor.map_zero, comp_zero]
  have hb : b v = 0 := by
    apply (ConcreteCategory.bijective_of_isIso e).1
    change e (b v) = e 0
    rw [map_zero]
    have hi := ConcreteCategory.congr_hom hcomp (a u)
    change e (((T X x).map p) (a u)) = 0 at hi
    exact (congrArg e hg.symm).trans hi
  have hb' : b v = b 0 := hb.trans b.hom.map_zero.symm
  obtain ⟨V,hxV,i,j,h⟩ := (P X L n).germ_eq x hx hx v 0 hb'
  exact hu V hxV i (h.trans ((P X L n).map j.op).hom.map_zero)

#print axioms homologyMap_ne_zero_of_local_class

end
end MumfordUpstream.SectionCohomologyStalkNonvanishing
