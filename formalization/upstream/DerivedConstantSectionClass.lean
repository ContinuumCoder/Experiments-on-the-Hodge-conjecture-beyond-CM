import Mumford.DerivedSingleUnit
import MumfordUpstream.DerivedPlusShiftHomology
import MumfordUpstream.ExactDerivedPlusFullComparison
import OAI.AlgebraicGeometry.Comparison.Betti.ShiftedHomSquare

/-! A map from the constant sheaf in the derived category determines
a hypercohomology class by evaluating its global section at the unit. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

private abbrev I := DerivedCategory.Plus.ι (C := C)
private abbrev Q := DerivedCategory.Plus.Q (C := C)
private abbrev R := F.rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor D n

abbrev singleZero (A : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj A, ⟨0,inferInstance⟩⟩

private def singleComparison (A : C) :
    I.obj (Q.obj (singleZero A)) ≅ (DerivedCategory.singleFunctor C 0).obj A :=
  (DerivedCategory.Plus.QCompιIso C).app (singleZero A) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ C 0).app A).symm

private def shiftComparison (K : CochainComplex.Plus C) (n : ℤ) :
    I.obj ((Q.obj K)⟦n⟧) ≅ (DerivedCategory.Q.obj K.obj)⟦n⟧ :=
  (I.commShiftIso n).app (Q.obj K) ≪≫
    (shiftFunctor (DerivedCategory C) n).mapIso ((DerivedCategory.Plus.QCompιIso C).app K)

/-- The bounded-below representative of a map from a single object
in the full derived category. -/
def plusClass {A : C} (K : CochainComplex.Plus C) (n : ℤ)
    (a : (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧) :
    ShiftedHom (Q.obj (singleZero A)) (Q.obj K) n :=
  I.preimage ((singleComparison A).hom ≫ a ≫ (shiftComparison K n).inv)

private theorem shiftComparison_natural {K L : CochainComplex.Plus C} (f : K ⟶ L) (n : ℤ) :
    I.map ((Q.map f)⟦n⟧') ≫ (shiftComparison L n).hom =
      (shiftComparison K n).hom ≫ (DerivedCategory.Q.map f.hom)⟦n⟧' := by
  let e := DerivedCategory.Plus.QCompιIso C
  let d := (I (C := C)).commShiftIso n
  let T := shiftFunctor (DerivedCategory C) n
  have h₀ : I.map ((Q.map f)⟦n⟧') ≫ d.hom.app (Q.obj L) =
      d.hom.app (Q.obj K) ≫ T.map (I.map (Q.map f)) := d.hom.naturality (Q.map f)
  have h₁ : I.map (Q.map f) ≫ e.hom.app L = e.hom.app K ≫ DerivedCategory.Q.map f.hom :=
    e.hom.naturality f
  have h₂ := congrArg T.map h₁
  simp only [Functor.map_comp] at h₂
  change I.map ((Q.map f)⟦n⟧') ≫ d.hom.app (Q.obj L) ≫ T.map (e.hom.app L) =
    (d.hom.app (Q.obj K) ≫ T.map (e.hom.app K)) ≫ T.map (DerivedCategory.Q.map f.hom)
  rw [← Category.assoc,h₀,Category.assoc,h₂,Category.assoc]

private theorem plusClass_natural {A : C} {K L : CochainComplex.Plus C} (f : K ⟶ L) (n : ℤ)
    (a : (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧) :
    plusClass L n (a ≫ (DerivedCategory.Q.map f.hom)⟦n⟧') =
      plusClass K n a ≫ (Q.map f)⟦n⟧' := by
  apply (I (C := C)).map_injective
  apply (cancel_mono (shiftComparison L n).hom).mp
  simp only [plusClass,Functor.map_preimage,Functor.map_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [shiftComparison_natural, Iso.inv_hom_id_assoc]

/-- Apply derived global sections to the original derived morphism.
The resulting map starts in degree zero at the un-derived sections
of the constant coefficient sheaf. -/
def derivedConstantSectionClass {A : C} (K : CochainComplex.Plus C) (n : ℤ)
    (a : (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧) :
    F.obj A ⟶ (H n).obj ((R F).obj (Q.obj K)) := by
  exact (Mumford.DerivedSingleUnit.singleLowestSectionsIso F A 0).hom ≫
    (H 0).shiftMap ((plusClass K n a).map (R F)) 0 n (add_zero n)

theorem derivedConstantSectionClass_natural {A : C} {K L : CochainComplex.Plus C} (f : K ⟶ L) (n : ℤ)
    (a : (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧) :
    derivedConstantSectionClass F L n (a ≫ (DerivedCategory.Q.map f.hom)⟦n⟧') =
      derivedConstantSectionClass F K n a ≫ (H n).map ((R F).map (Q.map f)) := by
  have h :
      (plusClass L n (a ≫ (DerivedCategory.Q.map f.hom)⟦n⟧')).map (R F) =
        (plusClass K n a).map (R F) ≫ ((R F).map (Q.map f))⟦n⟧' := by
    rw [plusClass_natural]
    unfold ShiftedHom.map
    have hn := ((R F).commShiftIso n).hom.naturality (Q.map f)
    simp only [Functor.comp_map] at hn
    rw [Functor.map_comp,Category.assoc,hn,Category.assoc]
  simp only [derivedConstantSectionClass,h,Functor.shiftMap_comp,Category.assoc]
  rfl

/-- A map from a single cochain complex defines an actual derived class
with the canonical single and shift comparisons. -/
def cochainConstantSectionClass {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (a : ShiftedHom (singleZero A) K n) :
    (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧ :=
  (singleComparison A).inv ≫ I.map (a.map Q) ≫ (shiftComparison K n).hom

theorem cochainConstantSectionClass_fullQuotient {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (a : ShiftedHom (singleZero A) K n) :
    cochainConstantSectionClass a =
      (a.map (CochainComplex.Plus.ι C)).map (DerivedCategory.Q (C := C)) := by
  let e := DerivedCategory.Plus.QCompιIso C
  let J := CochainComplex.Plus.ι C
  let P := DerivedCategory.Q (C := C)
  have h := ShiftedHom.map_naturality a e.hom
  rw [ShiftedHom.comp_mk₀,ShiftedHom.mk₀_comp,ShiftedHom.comp_map,ShiftedHom.comp_map] at h
  let S := (DerivedCategory.singleFunctorIsoCompQ C 0).app A
  have hsingle : (singleComparison A).inv ≫ e.hom.app (singleZero A) = S.hom := by
    let e₀ := e.app (singleZero A)
    change (S.hom ≫ e₀.inv) ≫ e₀.hom = S.hom
    rw [Category.assoc,e₀.inv_hom_id]
    exact Category.comp_id _
  have ht : I.map (a.map Q) ≫ (shiftComparison K n).hom =
      (a.map Q).map I ≫ (e.hom.app K)⟦n⟧' := by
    change I.map (a.map Q) ≫ ((I.commShiftIso n).hom.app (Q.obj K) ≫ _) =
      (I.map (a.map Q) ≫ (I.commShiftIso n).hom.app (Q.obj K)) ≫ _
    exact (Category.assoc _ _ _).symm
  unfold cochainConstantSectionClass
  calc
    _ = (singleComparison A).inv ≫ ((a.map Q).map I ≫ (e.hom.app K)⟦n⟧') := congrArg (_ ≫ ·) ht
    _ = (singleComparison A).inv ≫ (e.hom.app (singleZero A) ≫ (a.map J).map P) := congrArg (_ ≫ ·) h
    _ = S.hom ≫ (a.map J).map P := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hsingle)
    _ = _ := Category.id_comp _

private theorem plusClass_cochainConstantSectionClass {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (a : ShiftedHom (singleZero A) K n) :
    plusClass K n (cochainConstantSectionClass a) = a.map Q := by
  apply (I (C := C)).map_injective
  simp only [plusClass,cochainConstantSectionClass,Functor.map_preimage,Category.assoc,
    Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id]

/-- Evaluation on a class given by an actual cochain has the original
cochain representative under the derived global-sections unit. -/
theorem derivedConstantSectionClass_cochain {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (a : ShiftedHom (singleZero A) K n) :
    derivedConstantSectionClass F K n (cochainConstantSectionClass a) =
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).app (F.obj A)).inv ≫
        (H 0).map ((DerivedCategory.Plus.Q (C := D)).map (Mumford.DerivedSingleUnit.mapSingleIso F A 0).inv) ≫
        (H 0).shiftMap ((a.map F.mapCochainComplexPlus).map (DerivedCategory.Plus.Q (C := D)))
          0 n (add_zero n) ≫ (H n).map (F.rightDerivedFunctorPlusUnit.app K) := by
  let QD := DerivedCategory.Plus.Q (C := D)
  let u := F.rightDerivedFunctorPlusUnit
  have ht := ShiftedHom.map_naturality a u
  rw [ShiftedHom.comp_mk₀,ShiftedHom.mk₀_comp,ShiftedHom.comp_map,ShiftedHom.comp_map] at ht
  have he := congrArg (fun (m : ShiftedHom _ _ n) => (H 0).shiftMap m 0 n (add_zero n)) ht
  rw [Functor.shiftMap_comp,Functor.shiftMap_comp'] at he
  unfold derivedConstantSectionClass
  rw [plusClass_cochainConstantSectionClass,Mumford.DerivedSingleUnit.singleLowestSectionsIso_hom]
  simp only [Category.assoc]
  exact congrArg (fun x => _ ≫ (H 0).map (QD.map (Mumford.DerivedSingleUnit.mapSingleIso F A 0).inv) ≫ x) he.symm

section Pullback

variable {E : Type*} [Category E] [Abelian E] [HasDerivedCategory E]

/-- Evaluation of a shifted derived class is compatible with a
shift-compatible comparison of the derived sections functors. -/
theorem shiftMap_sections_natural
    (P : DerivedCategory.Plus C ⥤ DerivedCategory.Plus E)
    (G : DerivedCategory.Plus E ⥤ DerivedCategory.Plus D)
    [P.CommShift ℤ] [G.CommShift ℤ]
    (θ : R F ⟶ P ⋙ G) [NatTrans.CommShift θ ℤ]
    {A K : DerivedCategory.Plus C} {B : DerivedCategory.Plus E}
    (e : P.obj A ≅ B) (n : ℤ) (a : ShiftedHom A K n) :
    (H 0).shiftMap (a.map (R F)) 0 n (add_zero n) ≫ (H n).map (θ.app K) =
      (H 0).map (θ.app A ≫ G.map e.hom) ≫
        (H 0).shiftMap ((show ShiftedHom B (P.obj K) n from e.inv ≫ a.map P).map G)
          0 n (add_zero n) := by
  have h := ShiftedHom.map_naturality a θ
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at h
  have hz : G.map e.hom ≫
      (show ShiftedHom B (P.obj K) n from e.inv ≫ a.map P).map G =
        (a.map P).map G := by
    let w := a.map P
    change G.map e.hom ≫ (G.map (e.inv ≫ w) ≫ _) = G.map w ≫ _
    rw [← Category.assoc, ← G.map_comp, e.hom_inv_id_assoc]
  simp only [Functor.map_comp, Category.assoc]
  change (H 0).shiftMap (a.map (R F)) 0 n (add_zero n) ≫ ((H 0).shift n).map (θ.app K) =
    ((H 0).shift 0).map (θ.app A) ≫ ((H 0).shift 0).map (G.map e.hom) ≫
      (H 0).shiftMap ((show ShiftedHom B (P.obj K) n from e.inv ≫ a.map P).map G)
        0 n (add_zero n)
  rw [← Functor.shiftMap_comp, h, Functor.shiftMap_comp']
  apply congrArg (((H 0).shift 0).map (θ.app A) ≫ ·)
  rw [← (H 0).shiftMap_comp' (G.map e.hom), hz]

variable [EnoughInjectives E]

/-- A comparison of bounded-below classes and normalization in degree zero
determine the comparison of the evaluated classes in every degree. -/
theorem derivedConstantSectionClass_of_pullback
    (G : E ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    (P : DerivedCategory.Plus C ⥤ DerivedCategory.Plus E) [P.CommShift ℤ]
    (θ : R F ⟶ P ⋙ G.rightDerivedFunctorPlus) [NatTrans.CommShift θ ℤ]
    {A : C} {B : E} {K : CochainComplex.Plus C} {L : CochainComplex.Plus E} (n : ℤ)
    (e : P.obj (Q.obj (singleZero A)) ≅ (DerivedCategory.Plus.Q (C := E)).obj (singleZero B))
    (d : P.obj (Q.obj K) ⟶ (DerivedCategory.Plus.Q (C := E)).obj L)
    (a : (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧)
    (b : (DerivedCategory.singleFunctor E 0).obj B ⟶ (DerivedCategory.Q.obj L.obj)⟦n⟧)
    (m : F.obj A ⟶ G.obj B)
    (h₀ : (Mumford.DerivedSingleUnit.singleLowestSectionsIso F A 0).hom ≫
        (H 0).map (θ.app (Q.obj (singleZero A)) ≫ G.rightDerivedFunctorPlus.map e.hom) =
      m ≫ (Mumford.DerivedSingleUnit.singleLowestSectionsIso G B 0).hom)
    (h : plusClass L n b = (e.inv ≫ (plusClass K n a).map P) ≫ d⟦n⟧') :
    derivedConstantSectionClass F K n a ≫
        (H n).map (θ.app (Q.obj K) ≫ G.rightDerivedFunctorPlus.map d) =
      m ≫ derivedConstantSectionClass G L n b := by
  let S := G.rightDerivedFunctorPlus
  let f := plusClass K n a
  let g : ShiftedHom ((DerivedCategory.Plus.Q (C := E)).obj (singleZero B)) (P.obj (Q.obj K)) n :=
    e.inv ≫ f.map P
  have hShift := shiftMap_sections_natural F P S θ e n f
  have hb : (plusClass L n b).map S = g.map S ≫ (S.map d)⟦n⟧' := by
    have hN : S.map (d⟦n⟧') ≫ (S.commShiftIso n).hom.app ((DerivedCategory.Plus.Q (C := E)).obj L) =
        (S.commShiftIso n).hom.app (P.obj (Q.obj K)) ≫ (S.map d)⟦n⟧' :=
      (S.commShiftIso n).hom.naturality d
    change S.map (plusClass L n b) ≫ _ = (S.map g ≫ _) ≫ _
    rw [h,S.map_comp,Category.assoc,hN,← Category.assoc]
  unfold derivedConstantSectionClass
  rw [(H n).map_comp, hb, Functor.shiftMap_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hShift, ← Category.assoc (Mumford.DerivedSingleUnit.singleLowestSectionsIso F A 0).hom,
    h₀]
  exact Category.assoc _ _ _

end Pullback

section FullDerived

open MumfordUpstream.ExactDerivedPlusFullComparison
open OAI.AlgebraicGeometry.Comparison.Betti.ShiftedHomSquare

private abbrev quotientIso (K : CochainComplex.Plus C) :=
  (DerivedCategory.Plus.QCompιIso C).app K

/-- Realize the bounded-below class in the full derived category. -/
def fullConstantClass {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (a : ShiftedHom (Q.obj (singleZero A)) (Q.obj K) n) :
    (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧ :=
  transport I (singleComparison A) (quotientIso K).hom a

theorem plusClass_fullConstantClass {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (a : ShiftedHom (Q.obj (singleZero A)) (Q.obj K) n) :
    plusClass K n (fullConstantClass a) = a := by
  apply (I (C := C)).map_injective
  simp only [plusClass,fullConstantClass,transport,ShiftedHom.map,Functor.map_preimage,Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((I.commShiftIso n).hom.app (Q.obj K))]
  change I.map a ≫ (shiftComparison K n).hom ≫ (shiftComparison K n).inv = I.map a
  exact (congrArg (I.map a ≫ ·) (shiftComparison K n).hom_inv_id).trans (Category.comp_id _)

theorem fullConstantClass_plusClass {A : C} {K : CochainComplex.Plus C} {n : ℤ}
    (a : (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧) :
    fullConstantClass (plusClass K n a) = a := by
  let v := I.map (plusClass K n a)
  let t := (I.commShiftIso n).hom.app (Q.obj K)
  let w := (shiftFunctor (DerivedCategory C) n).map (quotientIso K).hom
  change (singleComparison A).inv ≫ (v ≫ t) ≫ w = a
  rw [Category.assoc v t w]
  change (singleComparison A).inv ≫ v ≫ (shiftComparison K n).hom = a
  dsimp only [v]
  simp only [plusClass,Functor.map_preimage,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

variable {E : Type*} [Category E] [Abelian E] [HasDerivedCategory E] [EnoughInjectives E]
  (T : C ⥤ E) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

private abbrev fromFull := T.mapDerivedCategory
private abbrev fromPlus := T.rightDerivedFunctorPlus
private abbrev comparison := exactDerivedPlusFullIso T

/-- The actual inverse-image operation on full derived classes is
compatible with the bounded-below model once the single and coefficient
comparisons are specified. -/
theorem plusClass_transport_exact
    {A : C} {B : E} {K : CochainComplex.Plus C} {L : CochainComplex.Plus E} {n : ℤ}
    (s : (fromPlus T).obj (Q.obj (singleZero A)) ≅ (DerivedCategory.Plus.Q (C := E)).obj (singleZero B))
    (t : (fromPlus T).obj (Q.obj K) ⟶ (DerivedCategory.Plus.Q (C := E)).obj L)
    (u : (fromFull T).obj ((DerivedCategory.singleFunctor C 0).obj A) ≅
      (DerivedCategory.singleFunctor E 0).obj B)
    (v : (fromFull T).obj (DerivedCategory.Q.obj K.obj) ⟶ DerivedCategory.Q.obj L.obj)
    (hs : (I (C := E)).map s.hom ≫ (singleComparison B).hom =
      (comparison T).hom.app (Q.obj (singleZero A)) ≫ (fromFull T).map (singleComparison A).hom ≫ u.hom)
    (ht : (fromFull T).map (quotientIso K).hom ≫ v =
      (comparison T).inv.app (Q.obj K) ≫ (I (C := E)).map t ≫ (quotientIso L).hom)
    (a : (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧) :
    plusClass L n (transport (fromFull T) u v a) = transport (fromPlus T) s t (plusClass K n a) := by
  let : NatTrans.CommShift (comparison T).hom ℤ := exactDerivedPlusFullIso_commShift T
  have h := transport_square (fromPlus T) (I (C := E)) (I (C := C)) (fromFull T)
    (comparison T) s (singleComparison B) (singleComparison A) u t (quotientIso L).hom
    (quotientIso K).hom v hs ht (plusClass K n a)
  change fullConstantClass (transport (fromPlus T) s t (plusClass K n a)) =
    transport (fromFull T) u v (fullConstantClass (plusClass K n a)) at h
  rw [fullConstantClass_plusClass] at h
  exact (congrArg (plusClass L n) h).symm.trans (plusClass_fullConstantClass _)

/-- The cochain isomorphism on constant coefficients obtained by applying
the coefficient functor to the single complex and then changing coefficients. -/
def exactCochainSingleIso {A : C} {B : E} (k : T.obj A ≅ B) :
    T.mapCochainComplexPlus.obj (singleZero A) ≅ singleZero B :=
  Mumford.DerivedSingleUnit.mapSingleIso T A 0 ≪≫
    (CochainComplex.Plus.fullyFaithfulι E).preimageIso ((CochainComplex.singleFunctor E 0).mapIso k)

/-- The single-object comparison on the bounded-below model. -/
def exactPlusSingleIso {A : C} {B : E} (k : T.obj A ≅ B) :
    (fromPlus T).obj (Q.obj (singleZero A)) ≅ (DerivedCategory.Plus.Q (C := E)).obj (singleZero B) :=
  (rightUnitIso T).symm.app (singleZero A) ≪≫
    (DerivedCategory.Plus.Q (C := E)).mapIso (exactCochainSingleIso T k)

/-- The usual exact comparison with a single complex in the full category. -/
def exactFullSingleIso {A : C} {B : E} (k : T.obj A ≅ B) :
    (fromFull T).obj ((DerivedCategory.singleFunctor C 0).obj A) ≅
      (DerivedCategory.singleFunctor E 0).obj B :=
  (T.mapDerivedCategorySingleFunctor 0).app A ≪≫ (DerivedCategory.singleFunctor E 0).mapIso k

theorem exactPlusSingleIso_hom {A : C} {B : E} (k : T.obj A ≅ B) :
    (exactPlusSingleIso T k).hom = plusCochainComparison T (exactCochainSingleIso T k).hom := by
  rfl

private theorem fullCochainSingle_square {A : C} {B : E} (k : T.obj A ≅ B) :
    fullCochainComparison T (exactCochainSingleIso T k).hom ≫
        ((DerivedCategory.singleFunctorIsoCompQ E 0).app B).inv =
      (fromFull T).map ((DerivedCategory.singleFunctorIsoCompQ C 0).app A).inv ≫
        (exactFullSingleIso T k).hom := by
  let q := DerivedCategory.Q (C := E)
  let m := HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0
  have hm : T.mapCochainComplexPlusCompι.inv.app (singleZero A) ≫
      (exactCochainSingleIso T k).hom.hom = m.hom.app A ≫
      (CochainComplex.singleFunctor E 0).map k.hom := by
    change 𝟙 _ ≫ (m.hom.app A ≫ (CochainComplex.singleFunctor E 0).map k.hom) = _
    exact Category.id_comp _
  simp only [fullCochainComparison,exactFullSingleIso,Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
  rw [← q.map_comp_assoc,hm,q.map_comp]
  simp only [Functor.mapDerivedCategorySingleFunctor, Iso.app_hom, Iso.app_inv, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.associator_hom_app,Functor.associator_inv_app,Functor.whiskerLeft_app,
    Functor.whiskerRight_app,Functor.comp_obj,Category.id_comp,Category.comp_id,Category.assoc]
  simp only [DerivedCategory.singleFunctorIsoCompQ,Functor.isoWhiskerLeft_inv,Functor.whiskerLeft_app,
    Iso.refl_hom,Iso.refl_inv,NatTrans.id_app]
  let g := T.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor C 0).obj A)
  let v := q.map (m.hom.app A)
  let w := q.map ((CochainComplex.singleFunctor E 0).map k.hom)
  let A₀ := (DerivedCategory.Q (C := C)).obj ((CochainComplex.singleFunctor C 0).obj A)
  change g ≫ v ≫ w ≫ 𝟙 _ = (fromFull T).map (𝟙 A₀) ≫ (fromFull T).map (𝟙 A₀) ≫ g ≫ v ≫ 𝟙 _ ≫ w
  simp only [(fromFull T).map_id A₀]
  exact (congrArg (g ≫ v ≫ ·) (Category.comp_id w)).trans
    ((Category.id_comp (𝟙 _ ≫ g ≫ v ≫ 𝟙 _ ≫ w)).trans ((Category.id_comp _).trans
      (congrArg (g ≫ v ≫ ·) (Category.id_comp w)))).symm

theorem exactSingleComparison_square {A : C} {B : E} (k : T.obj A ≅ B) :
    (I (C := E)).map (exactPlusSingleIso T k).hom ≫ (singleComparison B).hom =
      (comparison T).hom.app (Q.obj (singleZero A)) ≫ (fromFull T).map (singleComparison A).hom ≫
        (exactFullSingleIso T k).hom := by
  have ht := cochainComparison_square T (exactCochainSingleIso T k).hom
  have h := congrArg ((comparison T).hom.app (Q.obj (singleZero A)) ≫ ·) ht
  simp only [Category.assoc,Iso.hom_inv_id_app_assoc] at h
  rw [exactPlusSingleIso_hom]
  simp only [singleComparison,Iso.trans_hom,Iso.symm_hom,Functor.map_comp,Category.assoc]
  have h' : _ = (I (C := E)).map (plusCochainComparison T (exactCochainSingleIso T k).hom) ≫
      ((DerivedCategory.Plus.QCompιIso E).app (singleZero B)).hom := h
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ((DerivedCategory.singleFunctorIsoCompQ E 0).app B).inv) h'.symm).trans
      (by simp only [Category.assoc,fullCochainSingle_square]; rfl)))

/-- Transport an actual derived class through an exact coefficient functor
and a map of cochain complexes. -/
theorem plusClass_transport_cochain
    {A : C} {B : E} {K : CochainComplex.Plus C} {L : CochainComplex.Plus E} {n : ℤ}
    (k : T.obj A ≅ B) (m : T.mapCochainComplexPlus.obj K ⟶ L)
    (a : (DerivedCategory.singleFunctor C 0).obj A ⟶ (DerivedCategory.Q.obj K.obj)⟦n⟧) :
    plusClass L n (transport (fromFull T) (exactFullSingleIso T k) (fullCochainComparison T m) a) =
      transport (fromPlus T) (exactPlusSingleIso T k) (plusCochainComparison T m) (plusClass K n a) :=
  plusClass_transport_exact T _ _ _ _ (exactSingleComparison_square T k) (cochainComparison_square T m) a

end FullDerived

#print axioms derivedConstantSectionClass
#print axioms derivedConstantSectionClass_natural
#print axioms derivedConstantSectionClass_cochain
#print axioms shiftMap_sections_natural
#print axioms derivedConstantSectionClass_of_pullback
#print axioms plusClass_transport_exact
#print axioms plusClass_transport_cochain

end
end MumfordUpstream
