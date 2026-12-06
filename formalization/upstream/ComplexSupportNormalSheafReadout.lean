import MumfordUpstream.ComplexRelativeGlobalSections
import MumfordUpstream.OrdinaryLocalizationGlobalReadout
import MumfordUpstream.MapExtendHomologyCompatibility
import MumfordUpstream.ComplexSingularSupportForget

/-! The complex-forgetful derived support comparison retains the same
normal cohomology sheaf as the ordinary local cochain model. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.MapExtendHomologyCompatibility
open MumfordUpstream.DerivedExactCohomologyOnComplex
open MumfordUpstream.ComplexSingularSupportForget
open MumfordUpstream.RelativeSheafRationalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.SupportedRelativeMap
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8500000

private abbrev A (X : TopCat.{0}) := X.Sheaf AddCommGrpCat.{0}
private abbrev S (X : TopCat.{0}) := X.Sheaf (ModuleCat.{0} ℂ)
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev E := ComplexShape.embeddingUpNat
private abbrev F := complexSheafUnderlying
local instance normalReadoutAdditiveDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance normalReadoutComplexDerived (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance normalReadoutSiteDerived (X : TopCat.{0}) : HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _
local instance normalReadoutForgetAdditive (X : TopCat.{0}) : (F X).Additive := complexSheafUnderlying_additive X
local instance normalReadoutForgetLimits (X : TopCat.{0}) : PreservesFiniteLimits (F X) := complexSheafUnderlying_preservesFiniteLimits X
local instance normalReadoutForgetColimits (X : TopCat.{0}) : PreservesFiniteColimits (F X) := complexSheafUnderlying_preservesFiniteColimits X
local instance normalReadoutSupportAdditive (X : TopCat.{0}) (V : Opens X) : (sheafSectionsSupportedOutside X V).Additive where
  map_add {K L} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    rw [Preadditive.add_comp]
    simp [sheafSectionsSupportedOutside, Preadditive.comp_add]
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev Qₘ (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev H (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (A X) n

variable (X : TopCat.{0}) [MetrizableSpace X] [StronglyLocallyContractibleSpace X] (V : Opens X)

private abbrev K := regularComplexModuleSupport V
private abbrev J := supportedSingularSheafComplex k X V
private abbrev I := relativeSupportComplex X V

/-- The degree-two cohomology readout of the scalar-forgetful comparison
agrees with the ordinary supported singular comparison. -/
theorem complexSupportToInjective_normal_homology :
    (H X 2).map ((complexRelativeSupportUnderlyingIso X V).hom ≫
        (derivedComplexSingularSupportToInjective X V).hom) ≫
      (DerivedCategory.homologyFunctorFactors (A X) 2).hom.app (I X V).obj =
    (derivedExactCohomologyNatIso (F X) 2).hom.app ((Qₘ X).obj (K X V)) ≫
      (F X).map (regularComplexModuleSupport_homology V 2).hom ≫
      (complexSingularSupportedCohomologyIso X V 2).hom := by
  let h := H X 2
  let hₐ := DerivedCategory.homologyFunctorFactors (A X) 2
  let hₘ := DerivedCategory.homologyFunctorFactors (S X) 2
  let K := K X V
  let J := J X V
  let F := F X
  letI : F.Additive := complexSheafUnderlying_additive X
  letI : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive F
  letI : PreservesFiniteLimits F := complexSheafUnderlying_preservesFiniteLimits X
  letI : PreservesFiniteColimits F := complexSheafUnderlying_preservesFiniteColimits X
  let Z := ((F.mapHomologicalComplex (.up ℕ)).obj J)
  let W := F.mapCochainComplexPlus.obj K
  let X₀ := ((F.mapHomologicalComplex (.up ℕ)).obj (SheafResolution.singularSheafComplex X))
  let X₁ : CochainComplex.Plus (A X) := ⟨X₀.extend E,⟨0,inferInstance⟩⟩
  let L := sheafSectionsSupportedOutside X V
  let Y := L.mapCochainComplexPlus.obj X₁
  let C := complexSingularSupportDerivedIso X V
  let u := @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app K)
    (isIso_rightDerivedUnit_of_exact F K)
  let a := mapExtendCanonicalIso F J E
  let b := (E.extendFunctor (A X)).mapIso
    (supportedForgetCochainIso V (SheafResolution.singularSheafComplex X))
  let c := mapExtendCanonicalIso L X₀ E
  let e : W ⟶ Y := ⟨a.hom ≫ b.hom ≫ c.inv⟩
  let m := (K.obj.sc 2).mapHomologyIso F
  let p := (J.sc 2).mapHomologyIso F
  let j := J.extendHomologyIso E (j := 2) (j' := (2 : ℤ)) rfl
  let z := Z.extendHomologyIso E (j := 2) (j' := (2 : ℤ)) rfl
  let t := (complexRelativeSupportUnderlyingIso X V).hom ≫
    (derivedComplexSingularSupportToInjective X V).hom
  have ht : t = u.inv ≫ (Q X).map e ≫ C.hom := by
    unfold t complexRelativeSupportUnderlyingIso derivedComplexSingularSupportToInjective
    simp only [Iso.trans_hom,Functor.mapIso_hom, Iso.symm_hom,Category.assoc]
    erw [← (Q X).map_comp_assoc]
    rfl
  have hx : (derivedExactCohomologyNatIso F 2).hom.app ((Qₘ X).obj K) ≫
      F.map (regularComplexModuleSupport_homology V 2).hom =
    h.map u.inv ≫ hₐ.hom.app W.obj ≫ m.hom ≫ F.map j.hom := by
    have hc : (derivedExactCohomologyOnComplexIso F K 2).hom =
      h.map u.inv ≫ hₐ.hom.app W.obj ≫ m.hom := rfl
    have hj : (regularComplexModuleSupport_homology V 2).hom = (hₘ.app K.obj).hom ≫ j.hom := rfl
    rw [derivedExactCohomologyNatIso_hom_app_complex F K 2, hc, hj]
    have h0 : F.map (hₘ.app K.obj).inv ≫ F.map ((hₘ.app K.obj).hom ≫ j.hom) = F.map j.hom := by
      erw [← F.map_comp, Iso.inv_hom_id_assoc]
    erw [Category.assoc,h0]
    simp only [Category.assoc]
  have he : h.map ((Q X).map e) ≫ (hₐ.app Y.obj).hom =
      (hₐ.app W.obj).hom ≫ homologyMap e.hom (2 : ℤ) :=
    hₐ.hom.naturality e.hom
  have hm : m.hom ≫ F.map j.hom ≫ p.inv ≫ z.inv = homologyMap a.hom (2 : ℤ) := by
    have h₀ : m.hom ≫ F.map j.hom = homologyMap a.hom (2 : ℤ) ≫ z.hom ≫ p.hom :=
      (mapExtend_homology F J E (n := 2) (m := (2 : ℤ)) rfl).symm
    calc
      _ = (m.hom ≫ F.map j.hom) ≫ p.inv ≫ z.inv := (Category.assoc _ _ _).symm
      _ = (homologyMap a.hom (2 : ℤ) ≫ z.hom ≫ p.hom) ≫ p.inv ≫ z.inv :=
        congrArg (· ≫ p.inv ≫ z.inv) h₀
      _ = _ := by
        simp only [Category.assoc,p.hom_inv_id_assoc,z.hom_inv_id]
        erw [Category.comp_id]
  have ha : homologyMap e.hom (2 : ℤ) = homologyMap a.hom (2 : ℤ) ≫ homologyMap (b.hom ≫ c.inv) (2 : ℤ) :=
    HomologicalComplex.homologyMap_comp _ _ _
  let r := h.map C.hom ≫ (hₐ.app (I X V).obj).hom
  change h.map t ≫ (hₐ.app (I X V).obj).hom = _
  rw [reassoc_of% hx, ht]
  change h.map (u.inv ≫ (Q X).map e ≫ C.hom) ≫ (hₐ.app (I X V).obj).hom =
    h.map u.inv ≫ hₐ.hom.app W.obj ≫ m.hom ≫ F.map j.hom ≫
      p.inv ≫ z.inv ≫ homologyMap (b.hom ≫ c.inv) (2 : ℤ) ≫ (hₐ.app Y.obj).inv ≫ r
  simp only [h.map_comp,Category.assoc]
  erw [reassoc_of% hm, ← reassoc_of% ha]
  have hE : (hₐ.app W.obj).hom ≫ homologyMap e.hom (2 : ℤ) ≫ (hₐ.app Y.obj).inv =
      h.map ((Q X).map e) := by
    erw [← reassoc_of% he, Iso.hom_inv_id, Category.comp_id]
  erw [reassoc_of% hE]

#print axioms complexSupportToInjective_normal_homology

end
end MumfordUpstream.ComplexRegularSupportLine
