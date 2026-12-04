import MumfordUpstream.DerivedExactCohomologyRectangle

/-! # An underived composite comparison induces the same map in cohomology -/

namespace MumfordUpstream.DerivedExactCompositeCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedExactCohomologyRectangle
open OAI.AlgebraicGeometry.ComplexMultiplication.HomologyFunctorCoherence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000

variable {C D V : Type*} [Category C] [Category D] [Category V]
  [Abelian C] [Abelian D] [Abelian V]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory V]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives V]
  (F : C ⥤ D) (G : D ⥤ V) (L : C ⥤ V) [F.Additive] [G.Additive] [L.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G] [PreservesFiniteLimits L]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G] [PreservesFiniteColimits L]
  (η : F ⋙ G ≅ L) (n : ℤ)

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] := DerivedCategory.Plus.Q (C := A)
private abbrev H := DerivedCategory.Plus.homologyFunctor
private abbrev R := F.rightDerivedFunctorPlus
private abbrev S := G.rightDerivedFunctorPlus
private abbrev T := L.rightDerivedFunctorPlus
private abbrev ρ := ((rightDerivedCompositionIsoOfExact F G).symm ≪≫ rightDerivedNatIso η).hom
private abbrev a := (derivedExactCohomologyNatIso F n).hom
private abbrev b := (derivedExactCohomologyNatIso G n).hom
private abbrev c := (derivedExactCohomologyNatIso L n).hom
private abbrev e {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] (K : CochainComplex.Plus A) (n : ℤ) :=
  (DerivedCategory.homologyFunctorFactors A n).app K.obj

private theorem onComplex (K : CochainComplex.Plus C) :
    (H V n).map ((ρ F G L η).app ((Q C).obj K)) ≫ (c L n).app ((Q C).obj K) =
    (b G n).app ((R F).obj ((Q C).obj K)) ≫ G.map ((a F n).app ((Q C).obj K)) ≫
      η.hom.app ((H C n).obj ((Q C).obj K)) := by
  let h := H V n
  let X := F.mapCochainComplexPlus.obj K
  let Y := (F ⋙ G).mapCochainComplexPlus.obj K
  let Z := L.mapCochainComplexPlus.obj K
  let k := (Q C).obj K
  let u := G.rightDerivedFunctorPlusUnit.app X ≫ (S G).map (F.rightDerivedFunctorPlusUnit.app K)
  let v := L.rightDerivedFunctorPlusUnit.app K
  let p := (mapCochainComplexPlusCompNatIso F G η).hom.app K
  let x := (c L n).app k
  let y := (b G n).app ((R F).obj k) ≫ G.map ((a F n).app k)
  let w := η.hom.app ((H C n).obj k)
  let w₀ := η.hom.app (K.obj.homology n)
  let t₀ := (K.obj.sc n).mapHomologyIso (F ⋙ G)
  let t₁ := (K.obj.sc n).mapHomologyIso L
  let r := (ρ F G L η).app k
  let : IsIso (G.rightDerivedFunctorPlusUnit.app X) := isIso_rightDerivedUnit_of_exact G X
  let : IsIso (F.rightDerivedFunctorPlusUnit.app K) := isIso_rightDerivedUnit_of_exact F K
  let : Epi (h.map u) := show Epi (h.map (_ ≫ (S G).map (F.rightDerivedFunctorPlusUnit.app K))) from inferInstance
  have hu : u ≫ r = (Q V).map p ≫ v := (Category.assoc _ _ _).trans
    (rightDerivedCompNatIso_normalized F G η (fun _ => isIso_rightDerivedUnit_of_exact G _) K)
  have hv : h.map v ≫ x = (e Z n).hom ≫ t₁.hom ≫ L.map (e K n).inv := normalizedCohomologyUnit L n K
  have hy : h.map u ≫ y = (e Y n).hom ≫ t₀.hom ≫ G.map (F.map (e K n).inv) :=
    normalizedCohomologyComposite F G n K
  have hp : h.map ((Q V).map p) ≫ (e Z n).hom = (e Y n).hom ≫ homologyMap p.hom n :=
    (DerivedCategory.homologyFunctorFactors V n).hom.naturality p.hom
  have hw : w₀ ≫ L.map (e K n).inv = G.map (F.map (e K n).inv) ≫ w := (η.hom.naturality (e K n).inv).symm
  have hn : homologyMap p.hom n ≫ t₁.hom = t₀.hom ≫ w₀ := by
    have ht : (shortComplexFunctor V (.up ℤ) n).map p.hom = (K.obj.sc n).mapNatTrans η.hom := by
      ext <;> apply mapCochainComplexPlusCompNatIso_hom_f
    exact (congrArg (fun f => ShortComplex.homologyMap f ≫ t₁.hom) ht).trans
      (homologyComparison_natTrans (K.obj.sc n) (F ⋙ G) L η.hom)
  rw [← Category.assoc ((b G n).app _)]
  change h.map r ≫ x = y ≫ w
  apply (cancel_epi (h.map u)).mp
  calc
    _ = h.map ((Q V).map p) ≫ (h.map v ≫ x) := by rw [← h.map_comp_assoc, hu, h.map_comp_assoc]
    _ = (h.map ((Q V).map p) ≫ (e Z n).hom) ≫ t₁.hom ≫ L.map (e K n).inv := by rw [hv]; simp only [Category.assoc]
    _ = (e Y n).hom ≫ (homologyMap p.hom n ≫ t₁.hom) ≫ L.map (e K n).inv := by rw [hp]; simp only [Category.assoc]
    _ = (e Y n).hom ≫ t₀.hom ≫ (w₀ ≫ L.map (e K n).inv) := by rw [hn]; simp only [Category.assoc]
    _ = _ := by rw [hw]; simpa only [Category.assoc] using congrArg (· ≫ w) hy.symm

/-- The genuine exact derived comparison of a composite acts on the
cohomology sheaves by the original natural isomorphism. -/
theorem exactDerivedCompositeComparison_cohomology (A : DerivedCategory.Plus C) :
    (H V n).map ((ρ F G L η).app A) ≫ (c L n).app A =
    (b G n).app ((R F).obj A) ≫ G.map ((a F n).app A) ≫ η.hom.app ((H C n).obj A) := by
  let U := Q C
  let I := (InjectiveObject.ι C).mapCochainComplexPlus
  have : (I ⋙ U).EssSurj := (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions U
  let K := (I ⋙ U).objPreimage A
  let u := (I ⋙ U).objObjPreimageIso A
  let F₀ := ((R F) ⋙ (S G)) ⋙ H V n
  let F₁ := H C n ⋙ L
  let p : F₀ ⟶ F₁ := Functor.whiskerRight (ρ F G L η) _ ≫ (c L n)
  let q : F₀ ⟶ F₁ := (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (R F) (b G n) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (a F n) G ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (H C n) η.hom
  have hq (B : DerivedCategory.Plus C) : q.app B =
      (b G n).app ((R F).obj B) ≫ G.map ((a F n).app B) ≫ η.hom.app ((H C n).obj B) := by
    simp only [q, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  have hK : p.app ((I ⋙ U).obj K) = q.app ((I ⋙ U).obj K) := by
    rw [hq]
    exact onComplex F G L η n (I.obj K)
  let e₀ := F₀.mapIso u
  have hA : p.app A = q.app A := (cancel_epi e₀.hom).mp ((p.naturality u.hom).trans
    ((congrArg (· ≫ F₁.map u.hom) hK).trans (q.naturality u.hom).symm))
  exact hA.trans (hq A)

#print axioms exactDerivedCompositeComparison_cohomology

end

end MumfordUpstream.DerivedExactCompositeCohomology
