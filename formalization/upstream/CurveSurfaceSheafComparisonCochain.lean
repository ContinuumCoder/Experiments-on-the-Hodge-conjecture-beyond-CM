import MumfordUpstream.CurveBettiCochainModel
import MumfordUpstream.MapExtendHomologyCompatibility

/-! The cochain comparison used for a surface action is the
sheafification of the original comparison on all open sets. -/

namespace MumfordUpstream.CurveSurfaceSheafComparisonCochain

open CategoryTheory Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.MapExtendHomologyCompatibility
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev E := ComplexShape.embeddingUpNat
private abbrev R := ModuleCat.{0} ℚ
private abbrev C (S : TopCat.{0}) := RationalSheaves S
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) := preservesFilteredColimitsOfSize_of_univLE.{0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance (S : TopCat.{0}) : HasDerivedCategory (C S) := HasDerivedCategory.standard _
private abbrev G (S : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology S) R
private abbrev F (S : TopCat.{0}) := TopCat.Sheaf.forget R S
private abbrev shAdj (S : TopCat.{0}) := sheafificationAdjunction (Opens.grothendieckTopology S) R
local instance (S : TopCat.{0}) : (G S).Additive := Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) : (F S).Additive where map_add := rfl
local instance (S : TopCat.{0}) : (F S ⋙ G S).Additive where
  map_add {X Y} x y := by
    change (G S).map ((F S).map (x + y)) = (G S).map ((F S).map x) + (G S).map ((F S).map y)
    rw [Functor.map_add,Functor.map_add]

private abbrev Fz (S : TopCat.{0}) := (F S).mapHomologicalComplex (.up ℤ)
private abbrev Gz (S : TopCat.{0}) := (G S).mapHomologicalComplex (.up ℤ)
private abbrev Gn (S : TopCat.{0}) := (G S).mapHomologicalComplex (.up ℕ)

/-- The sheafification counit on the original complex of sheaves. -/
def counitCochainIso (S : TopCat.{0}) {I : Type} (c : ComplexShape I) :
    (F S).mapHomologicalComplex c ⋙ (G S).mapHomologicalComplex c ≅ 𝟭 _ :=
  NatIso.mapHomologicalComplex (asIso (shAdj S).counit) c ≪≫ Functor.mapHomologicalComplexIdIso _ _

private theorem counitCochainIso_hom_f (S : TopCat.{0}) {I : Type} (c : ComplexShape I)
    (K : HomologicalComplex (C S) c) (n : I) :
    ((counitCochainIso S c).hom.app K).f n = (shAdj S).counit.app (K.X n) := by
  change (shAdj S).counit.app (K.X n) ≫ 𝟙 _ = _
  exact Category.comp_id _

private theorem mapExtend_id (S : TopCat.{0}) (L : CochainComplex (C S) ℕ) :
    (mapExtendCanonicalIso (𝟭 (C S)) L E).hom ≫ (Functor.mapHomologicalComplexIdIso (C S) (.up ℤ)).hom.app
      (L.extend E) =
    (Functor.mapHomologicalComplexIdIso (C S) (.up ℤ)).hom.app (L.extend E) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases hr : E.r n with
  | none =>
    have h₀ : IsZero ((L.extend E).X n) := isZero_extend_X L E n (by
      intro i hi
      rw [← hi, E.r_f] at hr
      cases hr)
    exact (h₀.eq_of_tgt _ _)
  | some j =>
    have h : E.f j = n := E.f_eq_of_r_eq_some hr
    rw [comp_f,mapExtendCanonicalIso_hom_f _ _ _ h]
    change (L.extendXIso E h).hom ≫ (L.extendXIso E h).inv ≫ 𝟙 _ = 𝟙 _
    simp only [Iso.hom_inv_id_assoc]

private theorem counit_extend (S : TopCat.{0}) (L : CochainComplex (C S) ℕ) :
    (counitCochainIso S (.up ℤ)).hom.app (L.extend E) =
      (mapExtendCanonicalIso (F S ⋙ G S) L E).hom ≫
        extendMap ((counitCochainIso S (.up ℕ)).hom.app L) E := by
  let a : F S ⋙ G S ⟶ 𝟭 (C S) := (shAdj S).counit
  let u := a.mapHomologicalComplex (.up ℤ)
  let v := a.mapHomologicalComplex (.up ℕ)
  have h : u.app (L.extend E) ≫ (mapExtendCanonicalIso (𝟭 (C S)) L E).hom =
      (mapExtendCanonicalIso (F S ⋙ G S) L E).hom ≫ extendMap (v.app L) E :=
    mapExtendCanonicalIso_natTrans (F S ⋙ G S) L E a
  have hN : v.app L = (counitCochainIso S (.up ℕ)).hom.app L := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact (counitCochainIso_hom_f S (.up ℕ) L n).symm
  have hId : (mapExtendCanonicalIso (𝟭 (C S)) L E).hom =
      (Functor.mapHomologicalComplexIdIso (C S) (.up ℤ)).hom.app (L.extend E) := by
    have h := mapExtend_id S L
    change (mapExtendCanonicalIso (𝟭 (C S)) L E).hom ≫ 𝟙 _ = _ at h
    exact (Category.comp_id _).symm.trans h
  change u.app (L.extend E) ≫ (Functor.mapHomologicalComplexIdIso (C S) (.up ℤ)).hom.app _ = _
  rw [← hId, h, hN]

variable {X S : TopCat.{0}} (f : X ⟶ S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

private abbrev P := rationalSheafPushforward f
local instance : (P f).Additive where map_add := rfl
private abbrev Iₙ := ((P f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
private abbrev I𝕫 := (pushedComplex f (ofInjectiveResolution X I)).obj
private abbrev L := bettiPresheafComplex f
private abbrev ψ := mapExtendCanonicalIso (P f) I.cocomplex E
private abbrev ρ := mapExtendCanonicalIso (P f ⋙ F S) I.cocomplex E

/-- The original comparison into the actual presheaf underlying the
derived injective model, retaining its integer indexing. -/
def extendedBettiPresheafComparison : (L f).extend E ⟶ (Fz S).obj (I𝕫 f I) :=
  extendMap (toInjectivePresheaf f I) E ≫ (ρ f I).inv

/-- The native sheaf comparison is induced by the specified comparison
on every open, with the counit applied afterwards. -/
theorem bettiToPushComplex_sheafified :
    (mapExtendCanonicalIso (G S) (L f) E).hom ≫ (bettiToPushComplex f I).hom =
      (Gz S).map (extendedBettiPresheafComparison f I) ≫ (counitCochainIso S (.up ℤ)).hom.app (I𝕫 f I) := by
  let a := toInjectivePresheaf f I
  let G₀ := G S
  let F₀ := F S
  let : G₀.Additive := inferInstanceAs ((G S).Additive)
  let : F₀.Additive := inferInstanceAs ((F S).Additive)
  let μ := (counitCochainIso S (.up ℕ)).hom.app (Iₙ f I)
  let μ' := (counitCochainIso S (.up ℤ)).hom.app (I𝕫 f I)
  let ψA := mapExtendCanonicalIso G₀ (L f) E
  let ψB := mapExtendCanonicalIso G₀ (((F S).mapHomologicalComplex (.up ℕ)).obj (Iₙ f I)) E
  let ψF := mapExtendCanonicalIso F₀ (Iₙ f I) E
  let ψ' := (ψ f I)
  let b := (Gz S).map ((Fz S).map ψ'.hom)
  have hμ : bettiToPushModel f I = (Gn S).map a ≫ μ := by
    apply HomologicalComplex.Hom.ext
    funext n
    simp only [bettiToPushModel, comp_f]
    rfl
  have hr : (ρ f I).hom = (Fz S).map ψ'.hom ≫ ψF.hom := (mapExtendCanonicalIso_composition
    (P f) I.cocomplex E F₀).symm
  have hE : ψB.hom ≫ extendMap μ E =
      (Gz S).map ψF.inv ≫ (counitCochainIso S (.up ℤ)).hom.app ((Iₙ f I).extend E) := by
    rw [counit_extend]
    have hh : (Gz S).map ψF.hom ≫ ψB.hom = (mapExtendCanonicalIso (F S ⋙ G S) (Iₙ f I) E).hom :=
      mapExtendCanonicalIso_composition (F S) (Iₙ f I) E (G S)
    rw [← hh]
    simp only [Category.assoc]
    rw [← (Gz S).map_comp_assoc, ψF.inv_hom_id, (Gz S).map_id, Category.id_comp]
  have hu : (bettiToPushComplex f I).hom = extendMap (bettiToPushModel f I) E ≫ ψ'.inv := by
    unfold bettiToPushComplex
    let Q := CochainComplex.Plus.ι (C S)
    let N : CochainComplex.Plus (C S) := ⟨(Iₙ f I).extend E,⟨0,inferInstance⟩⟩
    let aN : Q.obj N ≅ Q.obj (pushedComplex f (ofInjectiveResolution X I)) := ψ'.symm
    change extendMap (bettiToPushModel f I) E ≫ Q.map (Q.preimageIso aN).hom = _
    change extendMap (bettiToPushModel f I) E ≫ Q.map (Q.preimage aN.hom) = _
    rw [Functor.map_preimage]
    rfl
  have hR : (ρ f I).inv = ψF.inv ≫ (Fz S).map ψ'.inv := by
    apply (cancel_mono (ρ f I).hom).mp
    rw [Iso.inv_hom_id, hr, Category.assoc, ← (Fz S).map_comp_assoc, Iso.inv_hom_id, (Fz S).map_id,
      Category.id_comp, ψF.inv_hom_id]
    rfl
  have hA : (Gz S).map (extendMap a E) ≫ ψB.hom = ψA.hom ≫ extendMap ((Gn S).map a) E :=
    mapExtendCanonicalIso_naturality (G S) (L f) E a
  rw [hu,hμ,extendMap_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hA.symm]
  change (Gz S).map (extendMap a E) ≫ ψB.hom ≫ extendMap μ E ≫ ψ'.inv =
    (Gz S).map (extendMap a E ≫ (ρ f I).inv) ≫ μ'
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hE, hR, Functor.map_comp]
  have hNat' := (counitCochainIso S (.up ℤ)).hom.naturality ψ'.inv
  exact congrArg (fun k => (Gz S).map (extendMap a E) ≫ (Gz S).map ψF.inv ≫ k) hNat'.symm

#print axioms bettiToPushComplex_sheafified

end
end MumfordUpstream.CurveSurfaceSheafComparisonCochain
