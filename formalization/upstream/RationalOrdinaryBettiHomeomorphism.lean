import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.RationalOpenCochainHomeomorphism
import MumfordUpstream.RationalPushResolutionGlobal

/-! Naturality of the precise ordinary Betti comparison used by the
canonical Leray and Deligne restriction maps. -/

namespace MumfordUpstream.RationalOrdinaryBettiHomeomorphism

open CategoryTheory HomologicalComplex Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveFiberStalk
open Mumford.RationalOpenCochainComparison
open MumfordUpstream.CurveBettiGlobalComparison MumfordUpstream.RationalRegularDerivedTransport
open MumfordUpstream.RationalResolutionDerivedGlobal MumfordUpstream.RationalPushResolutionGlobal
open MumfordUpstream.RationalPushResolutionSingle MumfordUpstream.RationalInjectiveHomeomorphism
open MumfordUpstream.RationalOpenCochainHomeomorphism MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev M := ModuleCat.{0} ℚ
private abbrev S := RationalSheaves
private abbrev A := constantRationalSheaf
private abbrev Γ := rationalGlobalSections
private abbrev D := derivedRationalGlobalSections
private abbrev E := ComplexShape.embeddingUpNat

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory M := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) M).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _

private abbrev QM := DerivedCategory.Plus.Q (C := M)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor M (n : ℤ)
private abbrev g (X : TopCat.{0}) := (Γ X).mapCochainComplexPlus
private abbrev topS (X : TopCat.{0}) := rationalSheafSections (⊤ : Opens X)
private abbrev St (X : TopCat.{0}) := (topS X).mapHomologicalComplex (.up ℕ)

variable {X Y : TopCat.{0}} (e : X ≅ Y)

private abbrev P := rationalSheafPushforward e.hom
local instance : (P e).Additive where map_add := rfl
local instance : (P e).IsEquivalence := (rationalSheafPushforwardEquivalence e).isEquivalence_functor

private abbrev Z {W : TopCat.{0}} (I : InjectiveResolution (A W)) := (St W).obj I.cocomplex
private abbrev topSpace (W : TopCat.{0}) := TopCat.of (⊤ : Opens W)
private abbrev pTop (f : X ⟶ Y) : topSpace X ⟶ topSpace Y := inverseImageOpenMap f (⊤ : Opens Y)

private theorem bettiPullback_top (n : ℕ) :
    Functor.singularCohomologyPullback Q e.hom n ≫ (singularCohomologyPresheafTopIso Q X n).inv =
      (singularCohomologyPresheafTopIso Q Y n).inv ≫ Functor.singularCohomologyPullback Q (pTop e.hom) n := by
  change Functor.singularCohomologyPullback Q e.hom n ≫
    Functor.singularCohomologyPullback Q (Opens.inclusionTopIso X).hom n =
    Functor.singularCohomologyPullback Q (Opens.inclusionTopIso Y).hom n ≫
    Functor.singularCohomologyPullback Q (pTop e.hom) n
  rw [← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp]
  rfl

variable (I : InjectiveResolution (A X)) (J : InjectiveResolution (A Y))

private abbrev J' := pushforwardInjectiveResolution e I
private abbrev σ := rationalConstantSheafMap e.hom
private abbrev s₀ := openResolutionPullback e I J
private abbrev d := (g Y).map (injectiveResolutionPlusMap J (J' e I) (σ e))
private abbrev v := (pushResolutionSectionsIso e I).hom

private theorem transport_constant_derived_global :
    QM.map (d e I J ≫ v e I) ≫ (resolutionDerivedGlobalIso I).hom =
    (resolutionDerivedGlobalIso J).hom ≫ (regularDerivedSectionsHomeomorphism e).inv := by
  let b := rationalSheafPushforwardConstantIso e
  let a := (DerivedCategory.Plus.singleFunctor (S Y) 0).map b.inv
  let c := (rightDerivedSingleTransport (P e) (Iso.refl ((P e).obj (A X))) 0).inv
  let T := (derivedSections_pushforwardIso e.hom).hom.app (constantRationalComplex X)
  have h₁ : QM.map (d e I J) ≫ (resolutionDerivedGlobalIso (J' e I)).hom =
      (resolutionDerivedGlobalIso J).hom ≫ (D Y).map a :=
    resolutionDerivedGlobalIso_naturality J (J' e I) (σ e)
  have h₂ : QM.map (v e I) ≫ (resolutionDerivedGlobalIso I).hom =
      (resolutionDerivedGlobalIso (J' e I)).hom ≫ (D Y).map c ≫ T :=
    pushResolutionSectionsIso_normalized e I
  have h₃ : (regularDerivedSectionsHomeomorphism e).inv = (D Y).map (a ≫ c) ≫ T := by
    change (D Y).map (derivedRationalPushforwardConstantIso e).inv ≫
      (derivedRationalGlobalSectionsPushforwardIso e).hom.app (constantRationalComplex X) = _
    rw [← derivedSections_pushforwardIso_eq_homeomorphism e]
    exact congrArg (fun k => (D Y).map k ≫ T) (rightDerivedSingleTransport_inv_change e b)
  calc
    _ = QM.map (d e I J) ≫ (QM.map (v e I) ≫ (resolutionDerivedGlobalIso I).hom) := by
      rw [QM.map_comp, Category.assoc]
    _ = (QM.map (d e I J) ≫ (resolutionDerivedGlobalIso (J' e I)).hom) ≫ (D Y).map c ≫ T := by
      rw [h₂]; simp only [Category.assoc]
    _ = _ := by rw [h₁, h₃, (D Y).map_comp]; simp only [Category.assoc]

private theorem transport_constant_integer_cohomology (n : ℕ) :
    homologyMap (d e I J ≫ v e I).hom (n : ℤ) ≫ (resolutionIntegerCohomologyIso I n).hom =
      (resolutionIntegerCohomologyIso J n).hom ≫ (H n).map (regularDerivedSectionsHomeomorphism e).inv := by
  let K := (g Y).obj (injectiveResolutionPlus J)
  let L := (g X).obj (injectiveResolutionPlus I)
  let a := d e I J ≫ v e I
  let u := ((DerivedCategory.homologyFunctorFactors M (n : ℤ)).app K.obj)
  let w := ((DerivedCategory.homologyFunctorFactors M (n : ℤ)).app L.obj)
  have hN : (H n).map (QM.map a) ≫ w.hom = u.hom ≫ homologyMap a.hom (n : ℤ) :=
    (DerivedCategory.homologyFunctorFactors M (n : ℤ)).hom.naturality a.hom
  have hD := congrArg (H n).map (transport_constant_derived_global e I J)
  apply (cancel_epi u.hom).mp
  change u.hom ≫ homologyMap a.hom (n : ℤ) ≫ w.inv ≫ (H n).map (resolutionDerivedGlobalIso I).hom =
    u.hom ≫ u.inv ≫ (H n).map (resolutionDerivedGlobalIso J).hom ≫ (H n).map (regularDerivedSectionsHomeomorphism e).inv
  rw [← Category.assoc u.hom, ← hN, Category.assoc, w.hom_inv_id_assoc, u.hom_inv_id_assoc,
    ← (H n).map_comp, ← (H n).map_comp]
  exact hD

private theorem transport_constant_top_sections (n : ℕ) :
    homologyMap ((St Y).map (s₀ e I J)) n ≫
      ((Z I).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫
      homologyMap (sectionsExtendIso I.cocomplex).inv.hom (n : ℤ) =
    ((Z J).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫
      homologyMap (sectionsExtendIso J.cocomplex).inv.hom (n : ℤ) ≫ homologyMap (d e I J ≫ v e I).hom (n : ℤ) := by
  let w := (St Y).map (s₀ e I J)
  let T := sectionsExtendIso I.cocomplex
  let U := sectionsExtendIso J.cocomplex
  let T' := sectionsExtendIso (J' e I).cocomplex
  let f := d e I J
  let g₀ := v e I
  let s := extendMap w E
  let x := (Z J).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl
  let y := (Z I).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl
  let forget := CochainComplex.Plus.ι M
  have hT : f.hom ≫ T'.hom.hom = U.hom.hom ≫ s := by
    exact congrArg forget.map (sectionsExtendIso_naturality (s₀ e I J))
  have hU : g₀.hom ≫ T.hom.hom = T'.hom.hom :=
    congrArg forget.map (pushResolutionSectionsIso_top e I)
  have hI : T.inv.hom ≫ T.hom.hom = 𝟙 _ := congrArg forget.map T.inv_hom_id
  have hJ : U.inv.hom ≫ U.hom.hom = 𝟙 _ := congrArg forget.map U.inv_hom_id
  have hth : homologyMap s (n : ℤ) ≫ y.hom = x.hom ≫ homologyMap w n :=
    extendHomologyIso_hom_naturality (φ := w) E (show E.f n = (n : ℤ) from rfl)
  have hEq : homologyMap w n ≫ y.inv = x.inv ≫ homologyMap s (n : ℤ) := by
    apply (cancel_epi x.hom).mp
    rw [← Category.assoc, ← hth, Category.assoc, y.hom_inv_id]
    exact (Category.comp_id _).trans (x.hom_inv_id_assoc _).symm
  change homologyMap w n ≫ y.inv ≫ homologyMap T.inv.hom (n : ℤ) =
    x.inv ≫ homologyMap U.inv.hom (n : ℤ) ≫ homologyMap (f.hom ≫ g₀.hom) (n : ℤ)
  rw [← Category.assoc, hEq, Category.assoc, ← homologyMap_comp, ← homologyMap_comp]
  apply congrArg (x.inv ≫ ·)
  apply congrArg (fun q => homologyMap q (n : ℤ))
  apply (cancel_mono T.hom.hom).mp
  simp only [Category.assoc, hI, hU, hT]
  simp only [← Category.assoc, hJ, Category.id_comp]
  exact Category.comp_id _

/-- The literal Betti pullback by a homeomorphism acts as the canonical
derived comparison of constant sheaves used in the Deligne complex. -/
theorem totalBettiSheafIso_homeomorphism {B C : TopCat.{0}} (j : X ⟶ B) (k : Y ⟶ C)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y] (n : ℕ) :
    (totalBettiSheafIso j I n).hom ≫ (H n).map (regularDerivedSectionsHomeomorphism e).hom =
      Functor.singularCohomologyPullback Q e.inv n ≫ (totalBettiSheafIso k J n).hom := by
  let h := (H n).mapIso (regularDerivedSectionsHomeomorphism e)
  let p := Functor.singularCohomologyPullback Q e.hom n
  let q := Functor.singularCohomologyPullback Q e.inv n
  let bx := (singularCohomologyPresheafTopIso Q X n).inv
  let by₀ := (singularCohomologyPresheafTopIso Q Y n).inv
  let rx := homologyMap (openToInjective I (⊤ : Opens X)) n
  let ry := homologyMap (openToInjective J (⊤ : Opens Y)) n
  let cs := homologyMap ((St Y).map (s₀ e I J)) n
  let tx := ((Z I).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫
    homologyMap (sectionsExtendIso I.cocomplex).inv.hom (n : ℤ)
  let ty := ((Z J).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫
    homologyMap (sectionsExtendIso J.cocomplex).inv.hom (n : ℤ)
  let lx := (resolutionIntegerCohomologyIso I n).hom
  let ly := (resolutionIntegerCohomologyIso J n).hom
  let r := homologyMap (d e I J ≫ v e I).hom (n : ℤ)
  let x := (totalBettiSheafIso j I n).hom
  let y := (totalBettiSheafIso k J n).hom
  let z := Functor.singularCohomologyPullback Q (pTop e.hom) n
  have hP : p ≫ bx = by₀ ≫ z := bettiPullback_top e n
  have hR : z ≫ rx = ry ≫ cs := openToInjective_homeomorphism e I J (⊤ : Opens Y) n
  have hT : cs ≫ tx = ty ≫ r := by
    simpa only [tx,ty,Category.assoc] using transport_constant_top_sections e I J n
  have hL : r ≫ lx = ly ≫ h.inv := transport_constant_integer_cohomology e I J n
  have hx : x = bx ≫ rx ≫ tx ≫ lx := by
    calc
      _ = bx ≫ rx ≫ ((Z I).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫
          homologyMap (sectionsExtendIso I.cocomplex).inv.hom (n : ℤ) ≫ lx := totalBettiSheafIso_normalized_top j I n
      _ = _ := by simp only [tx,Category.assoc]
  have hy : y = by₀ ≫ ry ≫ ty ≫ ly := by
    calc
      _ = by₀ ≫ ry ≫ ((Z J).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫
          homologyMap (sectionsExtendIso J.cocomplex).inv.hom (n : ℤ) ≫ ly := totalBettiSheafIso_normalized_top k J n
      _ = _ := by simp only [ty,Category.assoc]
  have hInv : p ≫ x = y ≫ h.inv := by
    calc
      _ = (p ≫ bx) ≫ rx ≫ tx ≫ lx := by rw [hx]; simp only [Category.assoc]
      _ = by₀ ≫ (z ≫ rx) ≫ tx ≫ lx := by rw [hP]; simp only [Category.assoc]
      _ = by₀ ≫ ry ≫ (cs ≫ tx) ≫ lx := by rw [hR]; simp only [Category.assoc]
      _ = by₀ ≫ ry ≫ ty ≫ (r ≫ lx) := by rw [hT]; simp only [Category.assoc]
      _ = _ := by rw [hL,hy]; simp only [Category.assoc]
  have hQ : q ≫ p = 𝟙 _ := by
    rw [← Functor.singularCohomologyPullback_comp, e.hom_inv_id, Functor.singularCohomologyPullback_id]
  change x ≫ h.hom = q ≫ y
  calc
    _ = (q ≫ p) ≫ x ≫ h.hom := by rw [hQ, Category.id_comp]
    _ = q ≫ (p ≫ x) ≫ h.hom := by simp only [Category.assoc]
    _ = _ := by rw [hInv]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

#print axioms totalBettiSheafIso_homeomorphism

end
end MumfordUpstream.RationalOrdinaryBettiHomeomorphism
