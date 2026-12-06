import MumfordUpstream.ComplexSingularSupportDerived
import MumfordUpstream.RelativeSheafRationalComplex
import MumfordUpstream.CochainExtensionComposition

/-! Actual relative cochains and the ambient singular sheaf restriction
sequence on the same open pair. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexSingularSupportForget
open MumfordUpstream.RelativeSheafRationalComplex MumfordUpstream.CochainExtensionComposition
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev B := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Uc : ModuleCat.{0} ℂ ⥤ B := forget₂ _ _
private abbrev F := Uc.mapHomologicalComplex (.up ℕ)
private abbrev e := ComplexShape.embeddingUpNat
private abbrev ex := ComplexShape.Embedding.extendFunctor e B
private abbrev top (X : TopCat.{0}) : Opens X := ⊤
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev ev := supportEvaluation
private abbrev evℤ (X : TopCat.{0}) (V : Opens X) := (ev X V).mapHomologicalComplex (.up ℤ)

variable (X : TopCat.{0}) (U : Opens X)

private abbrev K := ((sheafForget X).mapHomologicalComplex (.up ℕ)).obj (SheafResolution.singularSheafComplex X)
private abbrev S := sheafSectionsSupportedOutside X U
private abbrev O := openRestrictionPushforward X U
private abbrev L := (S X U).mapHomologicalComplex (.up ℕ)
private abbrev W := relativeOpenSubspace (U : Set X) (top X)
private abbrev raw := relativeCochainSequence C (TopCat.of (top X)) (W X U)
private abbrev ambient := supportRestrictionSectionsComplexShortComplex X U (top X) ((K X).extend e)

private instance relativeSequenceSupportAdditive : (S X U).Additive where
  map_add {P Q} f g := by
    apply (cancel_mono (kernel.ι _)).1
    rw [Preadditive.add_comp]
    simp [S,sheafSectionsSupportedOutside,Preadditive.comp_add]

/-- The local supported terms are evaluated before extension to integer degrees. -/
def supportGlobalExtend : (ambient X U).X₁ ≅
    (((ev X (top X)).mapHomologicalComplex (.up ℕ)).obj (additiveSingularSupport X U ℂ)).extend e :=
  (evℤ X (top X)).mapIso (mapExtendCanonicalIso (S X U) (K X) e) ≪≫
    mapExtendCanonicalIso (ev X (top X)) (additiveSingularSupport X U ℂ) e

private def intersectionCochainsToOpen :
    (raw X U).X₃ ⟶ OAI.AlgebraicTopology.Cohomology.Singular.Basic.singularCochains C (TopCat.of U) :=
  (relativeOpenIntersectionCochainsIso X C U (top X)).hom ≫
    (Functor.singularCochainsFunctor C).map (eqToHom (congrArg (fun V : Opens X => TopCat.of V) (top_inf_eq U).symm)).op

private theorem openEqToHom_point {V V' : Opens X} (h : V = V') (x : V) :
    ((eqToHom (congrArg (fun W : Opens X => TopCat.of W) h) x : V') : X) = (x : X) := by
  subst V'
  rfl

/-- On the subset removed from the top open, forget the outer subtype. -/
theorem relativeTopCochainRestriction : (raw X U).g ≫ intersectionCochainsToOpen X U =
    Functor.singularPullback C ((Opens.toTopCat X).map (homOfLE (le_top : U ≤ top X))) := by
  let P := Functor.singularCochainsFunctor C
  let a := subspaceCochainRestriction C (TopCat.of (top X)) (W X U)
  let b := (relativeOpenIntersectionCochainsIso X C U (top X)).hom
  let T := (fun V : Opens X => TopCat.of V)
  let j := eqToHom (congrArg T (top_inf_eq U).symm)
  let i := (Opens.toTopCat X).map (homOfLE (inf_le_left : top X ⊓ U ≤ top X))
  let k := (Opens.toTopCat X).map (homOfLE (le_top : U ≤ top X))
  have hk : j ≫ i = k := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact openEqToHom_point X (top_inf_eq U).symm x
  have h : a ≫ b = P.map i.op := relativeOpenIntersectionCochainsIso_restriction X C U (top X)
  have hp : i.op ≫ j.op = k.op := congrArg Quiver.Hom.op hk
  change a ≫ (b ≫ P.map j.op) = P.map k.op
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.map j.op) h).trans
    ((P.map_comp _ _).symm.trans (congrArg P.map hp)))

private def relativeOpenGlobalSectionsIso : O X U ⋙ ev X (top X) ≅ ev X U := by
  let V := top X
  let u : op (V ⊓ U) ≅ op U := eqToIso (congrArg op (top_inf_eq U))
  let a (L : A X) : (O X U ⋙ ev X V).obj L ≅ (ev X U).obj L :=
    supportedOutsideIntersectionIso X U V L ≪≫ L.presheaf.mapIso u
  refine NatIso.ofComponents a (fun {L M} m => ?_)
  change m.hom.app _ ≫ (a M).hom = (a L).hom ≫ m.hom.app (op U)
  change m.hom.app _ ≫ (M.presheaf.map _ ≫ M.presheaf.map u.hom) =
    (L.presheaf.map _ ≫ L.presheaf.map u.hom) ≫ m.hom.app (op U)
  rw [← M.presheaf.map_comp,← L.presheaf.map_comp]
  exact (m.hom.naturality _).symm

private def openGlobalIso : (ambient X U).X₃ ≅ ((evℤ X U).obj ((K X).extend e)) :=
  (NatIso.mapHomologicalComplex (relativeOpenGlobalSectionsIso X U) (.up ℤ)).app ((K X).extend e)

private def topSectionToOpen : ev X (top X) ⟶ ev X U :=
  Functor.whiskerLeft (sheafToPresheaf (Opens.grothendieckTopology X) B)
    ((evaluation (Opens X)ᵒᵖ B).map ((homOfLE (le_top : U ≤ top X)).op))

private def absoluteRawCochainMap (V : Opens X) :
    (F.obj (OAI.AlgebraicTopology.Cohomology.Singular.Basic.singularCochains C (TopCat.of V))).extend e ⟶
      (evℤ X V).obj ((K X).extend e) :=
  extendMap (F.map (OpenSheafComparison.singularCochainsToOpenSheafSections C X V)) e ≫
    (mapExtendCanonicalIso (ev X V) (K X) e).inv

private def supportRawCochainMap : (ex.obj (F.obj (raw X U).X₁)) ⟶ (ambient X U).X₁ :=
  extendMap (relativeToAdditiveSupport X U (top X) ℂ) e ≫ (supportGlobalExtend X U).inv

private def complementRawCochainMap : (ex.obj (F.obj (raw X U).X₃)) ⟶ (ambient X U).X₃ :=
  extendMap (F.map (intersectionCochainsToOpen X U)) e ≫
    absoluteRawCochainMap X U ≫ (openGlobalIso X U).inv

private theorem supportGlobalExtend_inclusion :
    (ambient X U).f ≫ (mapExtendCanonicalIso (ev X (top X)) (K X) e).hom =
      (supportGlobalExtend X U).hom ≫ extendMap
        (((ev X (top X)).mapHomologicalComplex (.up ℕ)).map
          (((sheafSectionsSupportedOutsideInclusion X U).mapHomologicalComplex (.up ℕ)).app (K X))) e := by
  let a := sheafSectionsSupportedOutsideInclusion X U
  let t := (a.mapHomologicalComplex (.up ℕ)).app (K X)
  let v := (a.mapHomologicalComplex (.up ℤ)).app ((K X).extend e)
  let Γ₀ := ev X (top X)
  let G := evℤ X (top X)
  let G₀ := Γ₀.mapHomologicalComplex (.up ℕ)
  let s₀ := (mapExtendCanonicalIso (S X U) (K X) e).hom
  let s₁ := (mapExtendCanonicalIso Γ₀ (additiveSingularSupport X U ℂ) e).hom
  let s₂ := (mapExtendCanonicalIso Γ₀ (K X) e).hom
  have h : v = s₀ ≫ extendMap t e := by
    have h₁ := mapExtendCanonicalIso_natTrans (S X U) (K X) e a
    erw [mapExtendCanonicalIso_id] at h₁
    exact (Category.comp_id v).symm.trans h₁
  have h' : G.map (extendMap t e) ≫ s₂ = s₁ ≫ extendMap (G₀.map t) e :=
    mapExtendCanonicalIso_naturality Γ₀ _ e t
  change G.map v ≫ s₂ = (G.map s₀ ≫ s₁) ≫ extendMap (G₀.map t) e
  erw [h,G.map_comp,Category.assoc,h',Category.assoc]

private theorem supportRawCochainMap_inclusion :
    supportRawCochainMap X U ≫ (ambient X U).f =
      extendMap (F.map (raw X U).f) e ≫ absoluteRawCochainMap X (top X) := by
  let a := relativeToAdditiveSupport X U (top X) ℂ
  let b := (supportGlobalExtend X U).hom
  let q := (mapExtendCanonicalIso (ev X (top X)) (K X) e).hom
  let z := F.map (OpenSheafComparison.singularCochainsToOpenSheafSections C X (top X))
  let m := (((ev X (top X)).mapHomologicalComplex (.up ℕ)).map
    (((sheafSectionsSupportedOutsideInclusion X U).mapHomologicalComplex (.up ℕ)).app (K X)))
  have hh : a ≫ m = F.map (raw X U).f ≫ z := relativeToAdditiveSupport_inclusion X U (top X) ℂ
  apply (cancel_mono q).mp
  change (extendMap a e ≫ (supportGlobalExtend X U).inv) ≫ (ambient X U).f ≫ q =
    extendMap (F.map (raw X U).f) e ≫ (extendMap z e ≫ (mapExtendCanonicalIso (ev X (top X)) (K X) e).inv) ≫ q
  simp only [Category.assoc]
  erw [supportGlobalExtend_inclusion, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    ← extendMap_comp, ← extendMap_comp, hh]

private theorem openGlobalIso_restriction : (ambient X U).g ≫ (openGlobalIso X U).hom =
    ((topSectionToOpen X U).mapHomologicalComplex (.up ℤ)).app ((K X).extend e) := by
  apply HomologicalComplex.Hom.ext
  funext n
  let P := ((K X).extend e).X n
  let V := top X
  let t : op (V ⊓ U) ≅ op U := eqToIso (congrArg op (top_inf_eq U))
  let k := (supportedOutsideIntersectionIso X U V P).hom
  have h := FlasqueSections.TopCat.Sheaf.toOpenRestrictionPushforward_intersection X U V P
  change (ev X V).map ((toOpenRestrictionPushforward X U).app P) ≫ (k ≫ P.presheaf.map t.hom) =
    P.presheaf.map (homOfLE (le_top : U ≤ V)).op
  erw [← Category.assoc,h,← P.presheaf.map_comp]
  exact congrArg P.presheaf.map (Subsingleton.elim _ _)

private theorem complementRawCochainMap_restriction :
    absoluteRawCochainMap X (top X) ≫ (ambient X U).g =
      extendMap (F.map (raw X U).g) e ≫ complementRawCochainMap X U := by
  let v := ev X (top X)
  let w := ev X U
  let z := topSectionToOpen X U
  let f := homOfLE (le_top : U ≤ top X)
  let k := Functor.singularPullback C ((Opens.toTopCat X).map f)
  let a := OpenSheafComparison.singularCochainsToOpenSheafSections C X (top X)
  let a' := OpenSheafComparison.singularCochainsToOpenSheafSections C X U
  let p := (mapExtendCanonicalIso v (K X) e)
  let q := (mapExtendCanonicalIso w (K X) e)
  let b := (openGlobalIso X U).hom
  let t := (z.mapHomologicalComplex (.up ℕ)).app (K X)
  have h : ((z.mapHomologicalComplex (.up ℤ)).app ((K X).extend e)) ≫ q.hom =
      p.hom ≫ extendMap t e := mapExtendCanonicalIso_natTrans v (K X) e z
  have hh : F.map a ≫ t = F.map k ≫ F.map a' := by
    change F.map a ≫ F.map (OpenSheafComparison.singularSheafSectionsRestriction C X f) = _
    rw [← F.map_comp,← F.map_comp]
    exact congrArg F.map (OpenSheafComparison.singularCochainsToOpenSheafSections_naturality C X f).symm
  apply (cancel_mono (b ≫ q.hom)).mp
  change (extendMap (F.map a) e ≫ p.inv) ≫ (ambient X U).g ≫ b ≫ q.hom =
    (extendMap (F.map (raw X U).g) e ≫ (extendMap (F.map (intersectionCochainsToOpen X U)) e ≫
      (extendMap (F.map a') e ≫ q.inv) ≫ (openGlobalIso X U).inv)) ≫ b ≫ q.hom
  simp only [Category.assoc]
  have hb : (openGlobalIso X U).inv ≫ b ≫ q.hom = q.hom := (openGlobalIso X U).inv_hom_id_assoc _
  erw [reassoc_of% (openGlobalIso_restriction X U), h, p.inv_hom_id_assoc, hb, q.inv_hom_id,
    Category.comp_id, ← extendMap_comp, hh]
  have hk : F.map (raw X U).g ≫ F.map (intersectionCochainsToOpen X U) = F.map k :=
    (F.map_comp _ _).symm.trans (congrArg F.map (relativeTopCochainRestriction X U))
  have hk' : extendMap (F.map (raw X U).g) e ≫ extendMap (F.map (intersectionCochainsToOpen X U)) e =
      extendMap (F.map k) e := (extendMap_comp _ _ _).symm.trans (congrArg (fun z => extendMap z e) hk)
  erw [extendMap_comp, reassoc_of% hk']

/-- The literal relative cochains map to the ambient singular sheaf
sequence, with the canonical sections map in both the absolute terms. -/
def relativeTopSingularSequenceMap : ((raw X U).map F |>.map ex) ⟶ ambient X U where
  τ₁ := supportRawCochainMap X U
  τ₂ := absoluteRawCochainMap X (top X)
  τ₃ := complementRawCochainMap X U
  comm₁₂ := supportRawCochainMap_inclusion X U
  comm₂₃ := complementRawCochainMap_restriction X U

theorem relativeTopSingularSequenceMap_τ₃ : (relativeTopSingularSequenceMap X U).τ₃ =
    extendMap (F.map (intersectionCochainsToOpen X U)) e ≫
      absoluteRawCochainMap X U ≫ (openGlobalIso X U).inv := rfl

#print axioms relativeTopCochainRestriction
#print axioms supportRawCochainMap_inclusion
#print axioms relativeTopSingularSequenceMap

end
end MumfordUpstream.ComplexSupportInjective
