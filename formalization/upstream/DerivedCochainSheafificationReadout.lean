import MumfordUpstream.FlasqueSectionTruncation
import OAI.AlgebraicTopology.Support.SectionRestrictionCone

/-! A common presheaf of ordinary cochains identifies two supported
derived models together with their actual global Betti readouts. -/

namespace MumfordUpstream.DerivedCochainSheafificationReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf
open MumfordUpstream.CubicSupportBetti MumfordUpstream.FlasqueSectionTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev U (X : TopCat.{0}) := TopCat.Sheaf.forget Ab X
private abbrev S (X : TopCat.{0}) := presheafToSheaf (J X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev z := ComplexShape.up ℤ
private abbrev E (X : TopCat.{0}) (W : Opens X) := (supportEvaluation X W).mapHomologicalComplex z

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (S X).Additive := Functor.additive_of_preserves_binary_products _
local instance (X : TopCat.{0}) : (U X).Additive := ⟨by intros; rfl⟩

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev Qₐ := DerivedCategory.Plus.Q (C := Ab)
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n

variable {X : TopCat.{0}}

private abbrev Psh := (Opens X)ᵒᵖ ⥤ CochainComplex Ab ℤ

/-- Presheaf of cochain sections of a sheaf complex. -/
def sectionComplexPresheaf (K : CochainComplex (A X) ℤ) : Psh (X := X) where
  obj W := (E X W.unop).obj K
  map j := (supportEvaluationRestriction X j.unop |>.mapHomologicalComplex z).app K
  map_id W := HomologicalComplex.Hom.ext (funext fun _ => ((K.X _).obj.map_id W))
  map_comp f g := HomologicalComplex.Hom.ext (funext fun _ => ((K.X _).obj.map_comp f g))

/-- Evaluate a sheaf cochain map on every open. -/
def sectionComplexPresheafMap {K L : CochainComplex (A X) ℤ} (f : K ⟶ L) :
    sectionComplexPresheaf K ⟶ sectionComplexPresheaf L where
  app W := (E X W.unop).map f
  naturality _ _ j := (((supportEvaluationRestriction X j.unop).mapHomologicalComplex z).naturality f).symm

private def asPresheafComplex (P : Psh (X := X)) : CochainComplex (X.Presheaf Ab) ℤ where
  X n := P ⋙ HomologicalComplex.eval Ab z n
  d i j :=
    { app W := (P.obj W).d i j
      naturality _ _ q := (P.map q).comm i j }
  shape i j h := NatTrans.ext (funext fun W => (P.obj W).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun W => (P.obj W).d_comp_d i j k)

private def asPresheafComplexMap {P R : Psh (X := X)} (a : P ⟶ R) :
    asPresheafComplex P ⟶ asPresheafComplex R where
  f n := Functor.whiskerRight a (HomologicalComplex.eval Ab z n)
  comm' i j _ := NatTrans.ext (funext fun W => (a.app W).comm i j)

private abbrev Sh (P : Psh (X := X)) : CochainComplex (A X) ℤ :=
  ((S X).mapHomologicalComplex z).obj (asPresheafComplex P)

private theorem lowerBound (P : Psh (X := X)) (a : ℤ) (h : ∀ W, (P.obj W).IsStrictlyGE a) :
    (Sh P).IsStrictlyGE a := by
  let L := asPresheafComplex P
  have hL : L.IsStrictlyGE a := ⟨fun n hn => by
    have hna : n < a := by
      by_contra! h
      apply hn (n-a).toNat
      simp [ComplexShape.embeddingUpIntGE]
      omega
    apply (Functor.isZero_iff _).mpr
    intro W
    let : (P.obj W).IsStrictlyGE a := h W
    exact CochainComplex.isZero_of_isStrictlyGE _ a n hna⟩
  let : L.IsStrictlyGE a := hL
  infer_instance

/-- The sheafification of a uniformly bounded-below presheaf complex. -/
def sheafifiedPresheafComplex (P : Psh (X := X)) (a : ℤ) (h : ∀ W, (P.obj W).IsStrictlyGE a) :
    CochainComplex.Plus (A X) := ⟨Sh P,⟨a,lowerBound P a h⟩⟩

private def topUnit (P : Psh (X := X)) : P.obj (op ⊤) ⟶ (E X ⊤).obj (Sh P) where
  f n := (toSheafify (J X) ((asPresheafComplex P).X n)).app (op ⊤)
  comm' i j _ := congrArg (fun m => m.app (op (⊤ : Opens X)))
    (toSheafify_naturality (J X) ((asPresheafComplex P).d i j)).symm

private abbrev counit (X : TopCat.{0}) := (sheafificationAdjunction (J X) Ab).counit

private def sectionSheafification (K : CochainComplex (A X) ℤ) :
    Sh (sectionComplexPresheaf K) ≅ K :=
  (NatIso.mapHomologicalComplex (asIso (counit X)) z).app K

private def compare {P : Psh (X := X)} {K : CochainComplex (A X) ℤ}
    (a : P ⟶ sectionComplexPresheaf K) : Sh P ⟶ K :=
  ((S X).mapHomologicalComplex z).map (asPresheafComplexMap a) ≫ (sectionSheafification K).hom

private theorem compare_topUnit {P : Psh (X := X)} {K : CochainComplex (A X) ℤ}
    (a : P ⟶ sectionComplexPresheaf K) : topUnit P ≫ (E X ⊤).map (compare a) = a.app (op ⊤) := by
  apply HomologicalComplex.Hom.ext
  funext n
  let p := ((asPresheafComplex P).X n)
  let t := (asPresheafComplexMap a).f n
  let c := (counit X).app (K.X n)
  let e := TopCat.Sheaf.forget Ab X
  let u := toSheafify (J X) p
  let v := toSheafify (J X) (e.obj (K.X n))
  have hn : u ≫ (e.map ((S X).map t)) = t ≫ v := (toSheafify_naturality (J X) t).symm
  have ht : v ≫ e.map c = 𝟙 _ := (sheafificationAdjunction (J X) Ab).right_triangle_components _
  have h := (Category.assoc u (e.map ((S X).map t)) (e.map c)).symm.trans
    ((congrArg (· ≫ e.map c) hn).trans ((Category.assoc t v (e.map c)).trans
      ((congrArg (t ≫ ·) ht).trans (Category.comp_id t))))
  exact congrArg (fun m => m.app (op (⊤ : Opens X))) h

private theorem compare_quasiIso {P : Psh (X := X)} {K : CochainComplex (A X) ℤ}
    (a : P ⟶ sectionComplexPresheaf K) (ha : ∀ W, QuasiIso (a.app W)) : QuasiIso (compare a) := by
  let : QuasiIso (asPresheafComplexMap a) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro W
    exact ha W
  let p := (S X).mapHomologicalComplex z
  change QuasiIso (p.map (asPresheafComplexMap a) ≫ (sectionSheafification K).hom)
  infer_instance

variable {P : Psh (X := X)} (s : ℤ) (hP : ∀ W, (P.obj W).IsStrictlyGE s)
  {K : CochainComplex.Plus (A X)} (a : P ⟶ sectionComplexPresheaf K.obj)

private abbrev L := sheafifiedPresheafComplex P s hP
private abbrev t : L s hP ⟶ K := ⟨compare a⟩

/-- A sectionwise quasi-isomorphism of ordinary cochains identifies the
sheafified source with the specified derived model. -/
def derivedComparison (ha : ∀ W, QuasiIso (a.app W)) : (Q X).obj (L s hP) ≅ (Q X).obj K :=
  @asIso _ _ _ _ ((Q X).map (t s hP a))
    (Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) (t s hP a) (compare_quasiIso a ha))

private abbrev sourcePlus : CochainComplex.Plus Ab := ⟨P.obj (op ⊤),⟨s,hP _⟩⟩

/-- The map of ordinary top-open cochains into derived global sections
of the sheafified source uses the genuine sheafification unit. -/
def sourceGlobalMap (n : ℤ) : (P.obj (op ⊤)).homology n ⟶ (H n).obj ((G X).obj ((Q X).obj (L s hP))) :=
  ((DerivedCategory.homologyFunctorFactors Ab n).app (P.obj (op ⊤))).inv ≫
    (H n).map (Qₐ.map (⟨topUnit P⟩ : sourcePlus s hP ⟶ (Γ X).mapCochainComplexPlus.obj (L s hP)) ≫
      (Γ X).rightDerivedFunctorPlusUnit.app (L s hP))

/-- The derived comparison reads the original relative cochain class
in a flasque target through its actual sectionwise morphism. -/
theorem sourceGlobalMap_comparison (n t₀ : ℤ) [K.obj.IsStrictlyGE t₀] (hK : ∀ j, (K.obj.X j).IsFlasque)
    (ha : ∀ W, QuasiIso (a.app W)) :
    sourceGlobalMap s hP n ≫ (H n).map ((G X).map (derivedComparison s hP a ha).hom) ≫
        (sectionComparison X K n t₀ hK).hom = homologyMap (a.app (op ⊤)) n := by
  let p := (Γ X).rightDerivedFunctorPlusUnit.app (L s hP)
  let q := (Γ X).rightDerivedFunctorPlusUnit.app K
  let v : sourcePlus s hP ⟶ (Γ X).mapCochainComplexPlus.obj (L s hP) := ⟨topUnit P⟩
  let w := (Γ X).mapCochainComplexPlus.map (t s hP a)
  let b := (DerivedCategory.homologyFunctorFactors Ab n)
  let : IsIso q := globalUnit_isIso_of_flasque K t₀ hK
  have hn : Qₐ.map w ≫ q = p ≫ (G X).map ((Q X).map (t s hP a)) :=
    (Γ X).rightDerivedFunctorPlusUnit.naturality (t s hP a)
  have hf : (v ≫ w).hom = a.app (op ⊤) := compare_topUnit a
  have hm : (Qₐ.map v ≫ p) ≫ (G X).map ((Q X).map (t s hP a)) ≫ inv q = Qₐ.map (v ≫ w) := by
    simp only [Category.assoc]
    rw [← reassoc_of% hn,IsIso.hom_inv_id,Category.comp_id,← Qₐ.map_comp]
  let bK : (H n).obj (Qₐ.obj ((Γ X).mapCochainComplexPlus.obj K)) ⟶
      ((Γ X).mapCochainComplexPlus.obj K).obj.homology n := b.hom.app _
  let bP : (H n).obj (Qₐ.obj (sourcePlus s hP)) ≅ (P.obj (op ⊤)).homology n := b.app _
  have hb : (H n).map (Qₐ.map (v ≫ w)) ≫ bK = bP.hom ≫ homologyMap (v ≫ w).hom n :=
    b.hom.naturality (v ≫ w).hom
  change bP.inv ≫ (H n).map (Qₐ.map v ≫ p) ≫
      (H n).map ((G X).map ((Q X).map (t s hP a))) ≫ (H n).map (inv q) ≫ bK = _
  rw [← (H n).map_comp_assoc ((G X).map _),← (H n).map_comp_assoc,hm]
  rw [hb,bP.inv_hom_id_assoc,hf]

#print axioms sourceGlobalMap_comparison

end
end MumfordUpstream.DerivedCochainSheafificationReadout
