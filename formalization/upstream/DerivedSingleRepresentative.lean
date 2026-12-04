import Mumford.TwoTermHypercohomology
import OAI.AlgebraicTopology.Cohomology.Singular.Representatives

/-! # The cochain representative of a map from a single complex -/

namespace Mumford.DerivedSingleRepresentative

open CategoryTheory HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [Ring R]
local instance : HasDerivedCategory.{1} (ModuleCat.{0} R) := HasDerivedCategory.standard _

private abbrev D (R : Type) [Ring R] := ModuleCat.{0} R
private abbrev E := ComplexShape.embeddingUpIntGE 0

private theorem singleHomologyIso_hom (A : D R) (n : ℤ) :
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (D R) n).app A).hom =
      (DerivedCategory.homologyFunctorFactors (D R) n).hom.app ((CochainComplex.singleFunctor (D R) n).obj A) ≫
        (singleObjHomologySelfIso (.up ℤ) n A).hom := by
  unfold DerivedCategory.singleFunctorCompHomologyFunctorIso
  simp only [Iso.trans_hom, Iso.app_hom,
    DerivedCategory.singleFunctorsPostcompQIso, Iso.refl_hom, NatTrans.id_app, Functor.isoWhiskerRight_hom,
    Functor.mapIso_refl, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, NatTrans.comp_app]
  let F := DerivedCategory.homologyFunctor (D R) n
  let L := (CochainComplex.singleFunctor (D R) n).obj A
  let Y := (DerivedCategory.Q (C := D R)).obj L
  let s := (DerivedCategory.homologyFunctorFactors (D R) n).hom.app L ≫ (singleObjHomologySelfIso (.up ℤ) n A).hom
  change F.map (𝟙 Y) ≫ 𝟙 (F.obj Y) ≫ s = s
  simp only [F.map_id, Category.id_comp]

private theorem singleHomologyIso_inv (A : D R) (n : ℤ) :
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (D R) n).app A).inv ≫
      (DerivedCategory.homologyFunctorFactors (D R) n).hom.app ((CochainComplex.singleFunctor (D R) n).obj A) =
        (singleObjHomologySelfIso (.up ℤ) n A).inv := by
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (D R) n).app A
  let t := (DerivedCategory.homologyFunctorFactors (D R) n).app ((CochainComplex.singleFunctor (D R) n).obj A)
  let i := singleObjHomologySelfIso (.up ℤ) n A
  change e.inv ≫ t.hom = i.inv
  have h : e.hom = t.hom ≫ i.hom := singleHomologyIso_hom A n
  apply (cancel_mono i.hom).mp
  rw [Category.assoc, ← h, e.inv_hom_id, i.inv_hom_id]
  rfl

/-- A morphism out of a derived single complex takes each coefficient to
the cohomology class of the image of its actual cocycle. -/
theorem singleDerivedCochainClass (n : ℕ) (A : D R)
    (L : CochainComplex.Plus (D R)) (K : CochainComplex (D R) ℕ)
    (g : Mumford.TwoTermHypercohomology.single A (n : ℤ) ⟶ L)
    (e : L.obj ≅ K.extend E) (a : A) (z : Representatives.cochainCocycles K n)
    (hz : (((singleObjXSelf (.up ℤ) (n : ℤ) A).inv ≫ g.hom.f (n : ℤ) ≫ e.hom.f (n : ℤ)) ≫
        (K.extendXIso E (show E.f n = (n : ℤ) by simp [E])).hom) a = z.val) :
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso (D R) (n : ℤ)).app A).inv ≫
      (DerivedCategory.Plus.homologyFunctor (D R) (n : ℤ)).map ((DerivedCategory.Plus.Q (C := D R)).map g) ≫
      (DerivedCategory.homologyFunctorFactors (D R) (n : ℤ)).hom.app L.obj ≫
      homologyMap e.hom (n : ℤ) ≫ (K.extendHomologyIso E (show E.f n = (n : ℤ) by simp [E])).hom) a =
      Representatives.cochainClass K n z := by
  let N := (n : ℤ)
  let J := (CochainComplex.singleFunctor (D R) N).obj A
  let k := g.hom ≫ e.hom
  let x := singleObjCyclesSelfIso (.up ℤ) N A
  let X := singleObjXSelf (.up ℤ) N A
  let v := K.extendCyclesIso E (show E.f n = N by simp [E, N])
  let w := K.extendXIso E (show E.f n = N by simp [E, N])
  let u := K.extendHomologyIso E (show E.f n = N by simp [E, N])
  let y := (K.sc n).moduleCatCyclesIso
  let t := (DerivedCategory.homologyFunctorFactors (D R) N).app J
  let t' := (DerivedCategory.homologyFunctorFactors (D R) N).app L.obj
  let H := DerivedCategory.Plus.homologyFunctor (D R) N
  let Q := DerivedCategory.Plus.Q (C := D R)
  let η := ((DerivedCategory.singleFunctorCompHomologyFunctorIso (D R) N).app A).inv
  have hη : η ≫ H.map (Q.map g) ≫ t'.hom = (singleObjHomologySelfIso (.up ℤ) N A).inv ≫ homologyMap g.hom N := by
    have h := (DerivedCategory.homologyFunctorFactors (D R) N).hom.naturality g.hom
    change H.map (Q.map g) ≫ t'.hom = t.hom ≫ homologyMap g.hom N at h
    rw [h, ← Category.assoc]
    exact congrArg (fun f => f ≫ homologyMap g.hom N) (singleHomologyIso_inv A N)
  have hπ : (singleObjHomologySelfIso (.up ℤ) N A).inv = x.inv ≫ J.homologyπ N := by
    apply (cancel_mono (singleObjHomologySelfIso (.up ℤ) N A).hom).mp
    rw [Iso.inv_hom_id, Category.assoc, homologyπ_singleObjHomologySelfIso_hom, Iso.inv_hom_id]
  change (η ≫ H.map (Q.map g) ≫ t'.hom ≫ homologyMap e.hom N ≫ u.hom) a = _
  rw [reassoc_of% hη, ← homologyMap_comp_assoc, hπ, Category.assoc, homologyπ_naturality_assoc,
    homologyπ_extendHomologyIso_hom]
  rw [Representatives.cochainClass_eq_homologyπ]
  change (x.inv ≫ cyclesMap k N ≫ v.hom ≫ K.homologyπ n) a = (K.homologyπ n) (y.inv z)
  have hz' : (x.inv ≫ cyclesMap k N ≫ v.hom) a = y.inv z := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have hi : x.inv ≫ cyclesMap k N ≫ v.hom ≫ K.iCycles n = X.inv ≫ k.f N ≫ w.hom := by
      have hx : x.inv ≫ J.iCycles N = X.inv := singleObjCyclesSelfIso_inv_iCycles (.up ℤ) N A
      rw [extendCyclesIso_hom_iCycles, ← Category.assoc (cyclesMap k N), cyclesMap_i]
      change x.inv ≫ (J.iCycles N ≫ k.f N) ≫ w.hom = _
      simp only [Category.assoc, reassoc_of% hx]
    have hk : (K.iCycles n) (y.inv z) = z.val :=
      ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles z
    change (K.iCycles n) ((x.inv ≫ cyclesMap k N ≫ v.hom) a) = _
    rw [hk, ← ConcreteCategory.comp_apply, Category.assoc, Category.assoc, hi]
    exact hz
  rw [← Category.assoc (cyclesMap k N), ← Category.assoc, ConcreteCategory.comp_apply, hz']

#print axioms singleDerivedCochainClass

end

end Mumford.DerivedSingleRepresentative
