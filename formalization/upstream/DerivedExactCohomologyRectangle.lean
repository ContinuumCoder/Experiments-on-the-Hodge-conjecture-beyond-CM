import MumfordUpstream.DerivedExactCohomologyFunctor
import OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence

/-! # Exact coefficient comparisons preserve cohomology through a derived rectangle -/

namespace MumfordUpstream.DerivedExactCohomologyRectangle

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedExactCohomologyOnComplex
open OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

variable {C D E V : Type*} [Category C] [Category D] [Category E] [Category V]
  [Abelian C] [Abelian D] [Abelian E] [Abelian V]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory V]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E] [EnoughInjectives V]

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] :=
  DerivedCategory.Plus.Q (C := A)
private abbrev H := DerivedCategory.Plus.homologyFunctor
private abbrev d {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] := F.rightDerivedFunctorPlus

variable (F : C ⥤ D) (G : D ⥤ V) (J : C ⥤ E) (I : E ⥤ V)
  [F.Additive] [G.Additive] [J.Additive] [I.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G] [PreservesFiniteLimits J] [PreservesFiniteLimits I]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G] [PreservesFiniteColimits J] [PreservesFiniteColimits I]
  (η : F ⋙ G ≅ J ⋙ I)

/-- The derived comparison of two composite exact functors uses the indicated
underived natural isomorphism on coefficient sheaves. -/
def derivedExactRectangleIso : d F ⋙ d G ≅ d J ⋙ d I :=
  (rightDerivedCompositionIsoOfExact F G).symm ≪≫ rightDerivedNatIso η ≪≫ rightDerivedCompositionIsoOfExact J I

/-- The component of the comparison on a specified complex is normalized by
the actual termwise morphism and the canonical right-derived units. -/
theorem derivedExactRectangleIso_unit (K : CochainComplex.Plus C) :
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        (d G).map (F.rightDerivedFunctorPlusUnit.app K) ≫
        (derivedExactRectangleIso F G J I η).hom.app ((Q C).obj K) =
      (Q V).map ((mapCochainComplexPlusCompNatIso F G η).hom.app K) ≫
        I.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
        (d I).map (J.rightDerivedFunctorPlusUnit.app K) := by
  let P := (Q C).obj K
  let b := ((rightDerivedCompositionIsoOfExact F G).symm ≪≫ rightDerivedNatIso η).hom.app P
  let c := (rightDerivedCompositionIsoOfExact J I).hom.app P
  let u := G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)
  let v := (d G).map (F.rightDerivedFunctorPlusUnit.app K)
  let w := (Q V).map ((mapCochainComplexPlusCompNatIso F G η).hom.app K)
  let x := (J ⋙ I).rightDerivedFunctorPlusUnit.app K
  let y := I.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K)
  let z := (d I).map (J.rightDerivedFunctorPlusUnit.app K)
  have hb : u ≫ v ≫ b = w ≫ x :=
    rightDerivedCompNatIso_normalized F G η (fun _ => isIso_rightDerivedUnit_of_exact G _) K
  have hc : x ≫ c = y ≫ z := rightDerivedCompositionOfExact_unit_app J I K
  have hf : (derivedExactRectangleIso F G J I η).hom.app P = b ≫ c := by
    simp only [derivedExactRectangleIso, b, c, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rw [hf]
  change u ≫ v ≫ (b ≫ c) = w ≫ y ≫ z
  calc
    _ = (u ≫ v ≫ b) ≫ c := by simp only [Category.assoc]
    _ = (w ≫ x) ≫ c := congrArg (· ≫ c) hb
    _ = _ := (Category.assoc w x c).trans (congrArg (w ≫ ·) hc)

variable (n : ℤ)

private abbrev t {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    (K : CochainComplex.Plus A) (n : ℤ) := (DerivedCategory.homologyFunctorFactors A n).app K.obj

/-- The exact comparison in cohomology on a localized complex is normalized by its unit. -/
theorem normalizedCohomologyUnit (K : CochainComplex.Plus C) :
    (H D n).map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (derivedExactCohomologyNatIso F n).hom.app ((Q C).obj K) =
    (t (F.mapCochainComplexPlus.obj K) n).hom ≫
      ((K.obj.sc n).mapHomologyIso F).hom ≫ F.map (t K n).inv := by
  let u := F.rightDerivedFunctorPlusUnit.app K
  let : IsIso u := isIso_rightDerivedUnit_of_exact F K
  rw [derivedExactCohomologyNatIso_hom_app_complex]
  change (H D n).map u ≫ ((H D n).map (inv u) ≫
      (t (F.mapCochainComplexPlus.obj K) n).hom ≫ ((K.obj.sc n).mapHomologyIso F).hom) ≫ F.map (t K n).inv = _
  simp only [Category.assoc, ← (H D n).map_comp_assoc, IsIso.hom_inv_id, (H D n).map_id, Category.id_comp]

/-- For a composite of exact functors the cohomology comparisons compose in
the order dictated by the two canonical units. -/
theorem normalizedCohomologyComposite (K : CochainComplex.Plus C) :
    (H V n).map (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        (d G).map (F.rightDerivedFunctorPlusUnit.app K)) ≫
      (derivedExactCohomologyNatIso G n).hom.app ((d F).obj ((Q C).obj K)) ≫
      G.map ((derivedExactCohomologyNatIso F n).hom.app ((Q C).obj K)) =
    (t ((F ⋙ G).mapCochainComplexPlus.obj K) n).hom ≫
      ((K.obj.sc n).mapHomologyIso (F ⋙ G)).hom ≫ G.map (F.map (t K n).inv) := by
  let L := F.mapCochainComplexPlus.obj K
  let M := G.mapCochainComplexPlus.obj L
  let a := F.rightDerivedFunctorPlusUnit.app K
  let b := G.rightDerivedFunctorPlusUnit.app L
  let χ := (derivedExactCohomologyNatIso F n).hom.app ((Q C).obj K)
  let ψ := (derivedExactCohomologyNatIso G n).hom
  let X := (K.obj.sc n).mapHomologyIso F
  let Y := (L.obj.sc n).mapHomologyIso G
  have hn : (H V n).map ((d G).map a) ≫ ψ.app ((d F).obj ((Q C).obj K)) =
      ψ.app ((Q D).obj L) ≫ G.map ((H D n).map a) := ψ.naturality a
  change (H V n).map (b ≫ (d G).map a) ≫ ψ.app ((d F).obj ((Q C).obj K)) ≫ G.map χ = _
  calc
    _ = ((H V n).map b ≫ ψ.app ((Q D).obj L)) ≫ G.map ((H D n).map a ≫ χ) := by
      rw [(H V n).map_comp, G.map_comp]
      simpa only [Category.assoc] using congrArg (fun r => (H V n).map b ≫ r ≫ G.map χ) hn
    _ = ((t M n).hom ≫ Y.hom ≫ G.map (t L n).inv) ≫ G.map ((t L n).hom ≫ X.hom ≫ F.map (t K n).inv) := by
      rw [normalizedCohomologyUnit G n L, normalizedCohomologyUnit F n K]
    _ = _ := by
      have hh : G.map (t L n).inv ≫ G.map ((t L n).hom ≫ X.hom ≫ F.map (t K n).inv) =
          G.map (X.hom ≫ F.map (t K n).inv) := by
        rw [← G.map_comp, (t L n).inv_hom_id_assoc]
      have hcomp : ((K.obj.sc n).mapHomologyIso (F ⋙ G)).hom = Y.hom ≫ G.map X.hom :=
        homologyComparison_comp (K.obj.sc n) F G
      change _ = (t M n).hom ≫ ((K.obj.sc n).mapHomologyIso (F ⋙ G)).hom ≫ G.map (F.map (t K n).inv)
      rw [Category.assoc, Category.assoc, hh, hcomp, G.map_comp]
      simp only [Category.assoc]

private theorem cochainCohomologyRectangle (K : CochainComplex.Plus C) :
    homologyMap (((mapCochainComplexPlusCompNatIso F G η).hom.app K).hom) n ≫
        ((K.obj.sc n).mapHomologyIso (J ⋙ I)).hom =
      ((K.obj.sc n).mapHomologyIso (F ⋙ G)).hom ≫ η.hom.app (K.obj.homology n) := by
  have e : (shortComplexFunctor V (.up ℤ) n).map ((mapCochainComplexPlusCompNatIso F G η).hom.app K).hom =
      (K.obj.sc n).mapNatTrans η.hom := by
    ext <;> apply mapCochainComplexPlusCompNatIso_hom_f
  exact (congrArg (fun a => ShortComplex.homologyMap a ≫ ((K.obj.sc n).mapHomologyIso (J ⋙ I)).hom) e).trans
    (homologyComparison_natTrans (K.obj.sc n) (F ⋙ G) (J ⋙ I) η.hom)

private abbrev χF := (derivedExactCohomologyNatIso F n).hom
private abbrev χG := (derivedExactCohomologyNatIso G n).hom
private abbrev χJ := (derivedExactCohomologyNatIso J n).hom
private abbrev χI := (derivedExactCohomologyNatIso I n).hom

/-- The canonical derived comparison induces the indicated termwise rectangle
on cohomology, with no choice of an isomorphism of cohomology objects. -/
theorem derivedExactRectangleIso_cohomology (P : DerivedCategory.Plus C) :
    (H V n).map ((derivedExactRectangleIso F G J I η).hom.app P) ≫
        (χI I n).app ((d J).obj P) ≫ I.map ((χJ J n).app P) =
      (χG G n).app ((d F).obj P) ≫ G.map ((χF F n).app P) ≫ η.hom.app ((H C n).obj P) := by
  let Q₀ := Q C
  let S₀ := d F ⋙ d G ⋙ H V n
  let T₀ := H C n ⋙ J ⋙ I
  let α : S₀ ⟶ T₀ :=
    (Functor.associator (d F) (d G) (H V n)).inv ≫
    Functor.whiskerRight (derivedExactRectangleIso F G J I η).hom (H V n) ≫
    (Functor.associator (d J) (d I) (H V n)).hom ≫
    Functor.whiskerLeft (d J) (χI I n) ≫
    (Functor.associator (d J) (H E n) I).inv ≫
    Functor.whiskerRight (χJ J n) I ≫ (Functor.associator (H C n) J I).hom
  let β : S₀ ⟶ T₀ := Functor.whiskerLeft (d F) (χG G n) ≫
    (Functor.associator (d F) (H D n) G).inv ≫
    Functor.whiskerRight (χF F n) G ≫ (Functor.associator (H C n) F G).hom ≫
    Functor.whiskerLeft (H C n) η.hom
  have hα (T : DerivedCategory.Plus C) : α.app T =
      (H V n).map ((derivedExactRectangleIso F G J I η).hom.app T) ≫
        (χI I n).app ((d J).obj T) ≫ I.map ((χJ J n).app T) := by
    simp only [α, NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  have hβ (T : DerivedCategory.Plus C) : β.app T =
      (χG G n).app ((d F).obj T) ≫ G.map ((χF F n).app T) ≫ η.hom.app ((H C n).obj T) := by
    simp only [β, NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  have hc (K : CochainComplex.Plus C) : α.app (Q₀.obj K) = β.app (Q₀.obj K) := by
    let A := F.mapCochainComplexPlus.obj K
    let B := J.mapCochainComplexPlus.obj K
    let u := G.rightDerivedFunctorPlusUnit.app A ≫ (d G).map (F.rightDerivedFunctorPlusUnit.app K)
    let v := I.rightDerivedFunctorPlusUnit.app B ≫ (d I).map (J.rightDerivedFunctorPlusUnit.app K)
    let w := (mapCochainComplexPlusCompNatIso F G η).hom.app K
    let s := (derivedExactRectangleIso F G J I η).hom.app (Q₀.obj K)
    let h := H V n
    let x := (χI I n).app ((d J).obj (Q₀.obj K)) ≫ I.map ((χJ J n).app (Q₀.obj K))
    let y := (χG G n).app ((d F).obj (Q₀.obj K)) ≫ G.map ((χF F n).app (Q₀.obj K))
    let s₀ := (K.obj.sc n).mapHomologyIso (F ⋙ G)
    let s₁ := (K.obj.sc n).mapHomologyIso (J ⋙ I)
    let t₀ := t ((F ⋙ G).mapCochainComplexPlus.obj K) n
    let t₁ := t ((J ⋙ I).mapCochainComplexPlus.obj K) n
    let : IsIso (G.rightDerivedFunctorPlusUnit.app A) := isIso_rightDerivedUnit_of_exact G A
    let : IsIso (F.rightDerivedFunctorPlusUnit.app K) := isIso_rightDerivedUnit_of_exact F K
    let : IsIso u := show IsIso (G.rightDerivedFunctorPlusUnit.app A ≫ (d G).map
      (F.rightDerivedFunctorPlusUnit.app K)) from inferInstance
    let : Epi (h.map u) := inferInstance
    have hu : u ≫ s = (Q V).map w ≫ v := (Category.assoc _ _ _).trans
      (derivedExactRectangleIso_unit F G J I η K)
    have hh : h.map ((Q V).map w) ≫ t₁.hom = t₀.hom ≫ homologyMap w.hom n :=
      (DerivedCategory.homologyFunctorFactors V n).hom.naturality w.hom
    have hx : h.map v ≫ x = t₁.hom ≫ s₁.hom ≫ I.map (J.map (t K n).inv) :=
      normalizedCohomologyComposite J I n K
    have hy : h.map u ≫ y = t₀.hom ≫ s₀.hom ≫ G.map (F.map (t K n).inv) :=
      normalizedCohomologyComposite F G n K
    have he : η.hom.app (K.obj.homology n) ≫ I.map (J.map (t K n).inv) =
        G.map (F.map (t K n).inv) ≫ η.hom.app ((H C n).obj (Q₀.obj K)) :=
      (η.hom.naturality (t K n).inv).symm
    rw [hα, hβ]
    rw [← Category.assoc ((χG G n).app _)]
    change h.map s ≫ x = y ≫ η.hom.app ((H C n).obj (Q₀.obj K))
    apply (cancel_epi (h.map u)).mp
    calc
      _ = h.map ((Q V).map w) ≫ (h.map v ≫ x) := by rw [← h.map_comp_assoc, hu, h.map_comp_assoc]
      _ = (h.map ((Q V).map w) ≫ t₁.hom) ≫ s₁.hom ≫ I.map (J.map (t K n).inv) := by
        rw [hx]; simp only [Category.assoc]
      _ = t₀.hom ≫ (homologyMap w.hom n ≫ s₁.hom) ≫ I.map (J.map (t K n).inv) := by
        rw [hh]; simp only [Category.assoc]
      _ = t₀.hom ≫ s₀.hom ≫ (η.hom.app (K.obj.homology n) ≫ I.map (J.map (t K n).inv)) := by
        rw [cochainCohomologyRectangle F G J I η n K]; simp only [Category.assoc]; rfl
      _ = _ := by
        rw [he]
        simpa only [Category.assoc] using congrArg (· ≫ η.hom.app ((H C n).obj (Q₀.obj K))) hy.symm
  let Inc := (InjectiveObject.ι C).mapCochainComplexPlus
  have : (Inc ⋙ Q₀).EssSurj := (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions Q₀
  let K := (Inc ⋙ Q₀).objPreimage P
  let ε := (Inc ⋙ Q₀).objObjPreimageIso P
  let e := S₀.mapIso ε
  have hP : α.app P = β.app P := (cancel_epi e.hom).mp
    ((α.naturality ε.hom).trans
      ((congrArg (· ≫ T₀.map ε.hom) (hc (Inc.obj K))).trans (β.naturality ε.hom).symm))
  exact (hα P).symm.trans (hP.trans (hβ P))

#print axioms derivedExactRectangleIso_cohomology

end

end MumfordUpstream.DerivedExactCohomologyRectangle
