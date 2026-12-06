import MumfordUpstream.RegularComplexModuleSupportOrientation
import MumfordUpstream.ComplexGlobalDerivedUnit
import MumfordUpstream.DerivedExactCohomologyUnitReadout
import MumfordUpstream.ComplexRelativeSectionUnderlying
import MumfordUpstream.CochainExtensionComposition
import MumfordUpstream.MapExtendHomologyCompatibility
import MumfordUpstream.ComplexSingularSupportForget
import MumfordUpstream.SingularSupportCoefficientDerived
import OAI.AlgebraicTopology.Cohomology.Singular.SupportedRelativeComparison

/-! The supported global sections comparison with literal relative
cochains is defined over the original complex coefficient field. -/

namespace MumfordUpstream.ComplexRegularSupportLine

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.CochainExtensionComposition
open MumfordUpstream.MapExtendHomologyCompatibility
open OAI.AlgebraicTopology.Cohomology.Singular.SheafQuasiIso
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open MumfordUpstream.ComplexSingularSupportForget
open MumfordUpstream.CubicSupportBetti
open MumfordUpstream.RelativeSheafRationalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev S (X : TopCat.{0}) := X.Sheaf C
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev Γ (X : TopCat.{0}) : S X ⥤ C := Sheaf.Γ (J X) C
private abbrev Γ₀ (X : TopCat.{0}) : A X ⥤ B := Sheaf.Γ (J X) B
private abbrev ev (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev evC (X : TopCat.{0}) := (sheafSections (J X) C).obj (op (⊤ : Opens X))
private abbrev E := ComplexShape.embeddingUpNat

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (Sheaf (J X) B) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (J X) C).right_adjoint_additive
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (J X) B).right_adjoint_additive
local instance (X : TopCat.{0}) : (evC X).Additive where
  map_add := rfl
local instance evCZero (X : TopCat.{0}) : (evC X).PreservesZeroMorphisms where
  map_zero := by intros; rfl

variable (X : TopCat.{0}) [MetrizableSpace X] (U : Opens X)

private abbrev K := regularComplexModuleSupport U
private abbrev V := relativeOpenSubspace (U : Set X) (⊤ : Opens X)

private def forgetSupportComplexIso :
    (complexSheafUnderlying X).mapCochainComplexPlus.obj (K X U) ≅
      (⟨(additiveSingularSupport X U ℂ).extend E, ⟨0,inferInstance⟩⟩ : CochainComplex.Plus (A X)) := by
  let L := supportedSingularSheafComplex k X U
  let G := sheafForget X
  let e := mapExtendCanonicalIso G L E ≪≫
    (E.extendFunctor (A X)).mapIso
      (supportedForgetCochainIso U (OAI.AlgebraicTopology.Cohomology.Singular.SheafQuasiIso.sheafifiedCochainComplex
        (OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf.singularPresheafComplex k X)))
  exact (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso e

private theorem complexRelative_additive_unit :
    IsIso ((Γ₀ X).rightDerivedFunctorPlusUnit.app
      ((complexSheafUnderlying X).mapCochainComplexPlus.obj (K X U))) := by
  let W := (complexSheafUnderlying X).mapCochainComplexPlus.obj (K X U)
  let L : CochainComplex.Plus (A X) :=
    ⟨(additiveSingularSupport X U ℂ).extend E, ⟨0,inferInstance⟩⟩
  let q := DerivedCategory.Plus.Q (C := B)
  let Q := DerivedCategory.Plus.Q (C := A X)
  let g := (ev X).rightDerivedFunctorPlusUnit
  let : L.obj.IsStrictlyGE 0 := inferInstanceAs (CochainComplex.IsStrictlyGE ((additiveSingularSupport X U ℂ).extend E) 0)
  have hl (j : ℤ) : (L.obj.X j).IsFlasque := by
    apply FlasqueExtendNat.TopCat.extendNat_term_isFlasque
    exact additiveSingularSupport_flasque X U ℂ
  let : IsIso (g.app L) := globalUnit_isIso_of_flasque L 0 hl
  let e := forgetSupportComplexIso X U
  have h₁ : q.map ((ev X).mapCochainComplexPlus.map e.hom) ≫ g.app L =
      g.app W ≫ (ev X).rightDerivedFunctorPlus.map (Q.map e.hom) := g.naturality e.hom
  let : IsIso (g.app W ≫ (ev X).rightDerivedFunctorPlus.map (Q.map e.hom)) := by rw [← h₁]; infer_instance
  let : IsIso (g.app W) := IsIso.of_isIso_comp_right _ ((ev X).rightDerivedFunctorPlus.map (Q.map e.hom))
  let a : Γ₀ X ≅ ev X := Sheaf.ΓNatIsoSheafSections (J X) B isTerminalTop
  let m := (NatIso.mapHomologicalComplex a (.up ℤ)).app W.obj
  let b : (Γ₀ X).mapCochainComplexPlus.obj W ≅ (ev X).mapCochainComplexPlus.obj W :=
    (CochainComplex.Plus.fullyFaithfulι B).preimageIso m
  let h := (Γ₀ X).rightDerivedFunctorPlusUnit
  let r := (rightDerivedNatIso a).hom.app (Q.obj W)
  have h₂ : h.app W ≫ r = q.map b.hom ≫ g.app W := by
    exact Functor.rightDerivedNatTrans_app _ _ h g (CochainComplex.Plus.quasiIso (A X)) _ W
  let : IsIso (h.app W ≫ r) := by rw [h₂]; infer_instance
  exact IsIso.of_isIso_comp_right _ r

private def complexRelativeSectionsCohomologyIso (n : ℕ) :
    ((Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj
      (DerivedCategory.Plus.Q.obj (K X U)) ≅
    (supportedSingularSheafSections k X U ⊤).homology n := by
  let W := K X U
  let H := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let b := H.map ((Γ X).rightDerivedFunctorPlusUnit.app W)
  let : IsIso b := complexGlobalUnit_homology_isIso_of_additive_unit X W n (complexRelative_additive_unit X U)
  let S₀ := supportedSingularSheafComplex k X U
  let T := supportedSingularSheafSections k X U ⊤
  let a : Γ X ≅ evC X := Sheaf.ΓNatIsoSheafSections (J X) C isTerminalTop
  letI : (evC X).PreservesZeroMorphisms := ⟨by intros; rfl⟩
  exact (asIso b).symm ≪≫
    (DerivedCategory.homologyFunctorFactors C (n : ℤ)).app (((Γ X).mapCochainComplexPlus.obj W).obj) ≪≫
    homologyMapIso ((NatIso.mapHomologicalComplex a (.up ℤ)).app W.obj) (n : ℤ) ≪≫
    homologyMapIso (mapExtendCanonicalIso (evC X) S₀ E) (n : ℤ) ≪≫
    T.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl

/-- Complex-linear identification with the literal relative Betti cochains
for the open pair, using sheafification and derived sections. -/
def complexRelativeBettiToSupportedGlobal (n : ℕ) :
    relativeSingularCohomology k (TopCat.of (⊤ : Opens X)) (V X U) n ≅
    ((Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C (n : ℤ)).obj
      (DerivedCategory.Plus.Q.obj (K X U)) := by
  let f := SupportedRelativeMap.relativeToSupportedSheafSections k X U ⊤
  let : QuasiIso f := SupportedRelativeComparison.quasiIso_relativeToSupportedSheafSections_of_metrizable ℂ X U ⊤
  exact asIso (homologyMap f n) ≪≫ (complexRelativeSectionsCohomologyIso X U n).symm

/-- Forgetting coefficients sends the complex-linear supported model to the
additive singular support model used for the actual localization triangle. -/
def complexRelativeSupportUnderlyingIso :
    (complexSheafUnderlying X).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (K X U)) ≅
      derivedSingularSupport ℂ X U :=
  (@asIso _ _ _ _ ((complexSheafUnderlying X).rightDerivedFunctorPlusUnit.app (K X U))
      (isIso_rightDerivedUnit_of_exact _ _)).symm ≪≫
    (DerivedCategory.Plus.Q (C := A X)).mapIso (forgetSupportComplexIso X U)

/-- The scalar-forgetful comparison on global supported cohomology. -/
def complexRelativeSupportGlobalUnderlyingIso (n : ℤ) :
    (forget₂ C B).obj
        (((Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor C n).obj
          (DerivedCategory.Plus.Q.obj (K X U))) ≅
      (((ev X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n).obj
        (derivedSingularSupport ℂ X U)) := by
  let H := DerivedCategory.Plus.homologyFunctor B n
  let R := (Γ₀ X).rightDerivedFunctorPlus
  let Q := DerivedCategory.Plus.Q (C := A X)
  let e : Γ₀ X ≅ ev X := Sheaf.ΓNatIsoSheafSections (J X) B isTerminalTop
  exact complexUnderlyingHypercohomologyIso X (K X U) n ≪≫
    (R ⋙ H).mapIso (Q.mapIso (forgetSupportComplexIso X U)) ≪≫
    H.mapIso ((rightDerivedNatIso e).app (derivedSingularSupport ℂ X U))

private abbrev UC : C ⥤ B := forget₂ _ _
private abbrev K₀ := fun (X : TopCat.{0}) (U : Opens X) =>
  (⟨(additiveSingularSupport X U ℂ).extend E,⟨0,inferInstance⟩⟩ : CochainComplex.Plus (A X))

private def supportTopSectionsIso (X : TopCat.{0}) : Γ₀ X ≅ ev X :=
  Sheaf.ΓNatIsoSheafSections (J X) B isTerminalTop

private def supportTopCochainsIso (X : TopCat.{0}) (W : CochainComplex.Plus (A X)) :
    (Γ₀ X).mapCochainComplexPlus.obj W ≅ (ev X).mapCochainComplexPlus.obj W :=
  (CochainComplex.Plus.fullyFaithfulι B).preimageIso
    ((NatIso.mapHomologicalComplex (supportTopSectionsIso X) (.up ℤ)).app W.obj)

private theorem supportTopCochainsIso_derivedUnit (X : TopCat.{0})
    (W : CochainComplex.Plus (A X)) :
    (Γ₀ X).rightDerivedFunctorPlusUnit.app W ≫
      (rightDerivedNatIso (supportTopSectionsIso X)).hom.app
        ((DerivedCategory.Plus.Q (C := A X)).obj W) =
    (DerivedCategory.Plus.Q (C := B)).map (supportTopCochainsIso X W).hom ≫
      (ev X).rightDerivedFunctorPlusUnit.app W :=
  Functor.rightDerivedNatTrans_app _ _
    (Γ₀ X).rightDerivedFunctorPlusUnit (ev X).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso (A X)) _ W

/-- Comparison of the original cochains before deriving sections, with
the actual supported complex on the additive side. -/
def complexSupportGlobalCochainsUnderlyingIso :
    UC.mapCochainComplexPlus.obj ((Γ X).mapCochainComplexPlus.obj (K X U)) ≅
    (ev X).mapCochainComplexPlus.obj (K₀ X U) :=
  complexUnderlyingGlobalCochainsIso X (K X U) ≪≫
    (Γ₀ X).mapCochainComplexPlus.mapIso (forgetSupportComplexIso X U) ≪≫
    supportTopCochainsIso X (K₀ X U)

omit [MetrizableSpace X] in
/-- At the original support complexes the coefficient comparison commutes
with both global sections units. -/
theorem complexRelativeSupportGlobalUnderlyingIso_unit (n : ℤ) :
    let H := DerivedCategory.Plus.homologyFunctor C n
    let H₀ := DerivedCategory.Plus.homologyFunctor B n
    let Q₀ := DerivedCategory.Plus.Q (C := B)
    let W := (Γ X).mapCochainComplexPlus.obj (K X U)
    let u := @asIso _ _ _ _ (UC.rightDerivedFunctorPlusUnit.app W)
      (isIso_rightDerivedUnit_of_exact UC W)
    UC.map (H.map ((Γ X).rightDerivedFunctorPlusUnit.app (K X U))) ≫
      (complexRelativeSupportGlobalUnderlyingIso X U n).hom =
    (derivedExactCohomologyNatIso UC n).inv.app ((DerivedCategory.Plus.Q (C := C)).obj W) ≫
      H₀.map (u.inv ≫ Q₀.map (complexSupportGlobalCochainsUnderlyingIso X U).hom ≫
        (ev X).rightDerivedFunctorPlusUnit.app (K₀ X U)) := by
  intro H H₀ Q₀ W u
  let e := forgetSupportComplexIso X U
  let R := (Γ₀ X).rightDerivedFunctorPlus
  let Q := DerivedCategory.Plus.Q (C := A X)
  let a := (complexUnderlyingGlobalCochainsIso X (K X U)).hom
  let b := (Γ₀ X).mapCochainComplexPlus.map e.hom
  let v := (supportTopCochainsIso X (K₀ X U)).hom
  let h := (rightDerivedNatIso (supportTopSectionsIso X)).hom.app (Q.obj (K₀ X U))
  let g := (Γ₀ X).rightDerivedFunctorPlusUnit
  let W₀ := (complexSheafUnderlying X).mapCochainComplexPlus.obj (K X U)
  have hg : g.app W₀ ≫ R.map (Q.map e.hom) = Q₀.map b ≫ g.app (K₀ X U) :=
    (g.naturality e.hom).symm
  have hv : g.app (K₀ X U) ≫ h = Q₀.map v ≫ (ev X).rightDerivedFunctorPlusUnit.app (K₀ X U) :=
    supportTopCochainsIso_derivedUnit X (K₀ X U)
  have he := complexUnderlyingHypercohomologyIso_unit X (K X U) n
  change UC.map (H.map ((Γ X).rightDerivedFunctorPlusUnit.app (K X U))) ≫
    (complexUnderlyingHypercohomologyIso X (K X U) n).hom ≫
      H₀.map (R.map (Q.map e.hom)) ≫ H₀.map h = _
  rw [reassoc_of% he]
  change (derivedExactCohomologyNatIso UC n).inv.app _ ≫
    H₀.map (u.inv ≫ Q₀.map a ≫ g.app W₀) ≫ H₀.map (R.map (Q.map e.hom)) ≫ H₀.map h = _
  have hγ : (u.inv ≫ Q₀.map a ≫ g.app W₀) ≫ R.map (Q.map e.hom) ≫ h =
      u.inv ≫ Q₀.map (complexSupportGlobalCochainsUnderlyingIso X U).hom ≫
        (ev X).rightDerivedFunctorPlusUnit.app (K₀ X U) := by
    simp only [Category.assoc]
    erw [reassoc_of% hg, hv]
    simp only [← Category.assoc, ← Q₀.map_comp]
    rfl
  simp only [← H₀.map_comp, hγ]

private abbrev Cₙ := supportedSingularSheafComplex k X U
private abbrev Oₙ := additiveSingularSupport X U ℂ
private abbrev CW := ((Γ X).mapCochainComplexPlus.obj (K X U)).obj
private abbrev AW := ((ev X).mapCochainComplexPlus.obj (K₀ X U)).obj
private abbrev F := (UC.mapHomologicalComplex (.up ℤ))
private abbrev az := (ev X).mapHomologicalComplex (.up ℤ)
private abbrev csect := supportedSingularSheafSections k X U (⊤ : Opens X)
private abbrev g := complexSheafUnderlying X
private abbrev bΓ : Γ X ≅ evC X := Sheaf.ΓNatIsoSheafSections (J X) C isTerminalTop

/-- The integer-indexed global sections of the actual support complex. -/
def complexSupportGlobalCochainsExtendIso :
    CW X U ≅ (csect X U).extend E := by
  letI : (evC X).PreservesZeroMorphisms := evCZero X
  exact (NatIso.mapHomologicalComplex (bΓ X) (.up ℤ)).app (K X U).obj ≪≫
    mapExtendCanonicalIso (evC X) (Cₙ X U) E

private theorem complexSupportGlobalCochainsUnderlyingIso_hom :
    letI : (evC X).PreservesZeroMorphisms := evCZero X
    (complexSupportGlobalCochainsUnderlyingIso X U).hom.hom =
      (F).map ((NatIso.mapHomologicalComplex (bΓ X) (.up ℤ)).hom.app (K X U).obj) ≫
        (az X).map (forgetSupportComplexIso X U).hom.hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  let A₀ := (K X U).obj.X n
  let h := (forgetSupportComplexIso X U).hom.hom.f n
  let b := (bΓ X).hom.app A₀
  let σ := supportTopSectionsIso X
  letI : (g X).Additive := complexSheafUnderlying_additive X
  letI : (Γ₀ X).Additive := (constantSheafΓAdj (J X) B).right_adjoint_additive
  let : ((g X) ⋙ (Γ₀ X)).Additive := ⟨by intros; simp only [Functor.comp_map, Functor.map_add]⟩
  have h₁ :
      ((complexUnderlyingGlobalCochainsIso X (K X U)).hom.hom.f n) =
        (forgetSectionsIso X).hom.app A₀ :=
    mapCochainComplexPlusCompNatIso_hom_f (Γ X) UC (forgetSectionsIso X) (K X U) n
  have h₂ : (forgetSectionsIso X).hom.app A₀ = UC.map b ≫ σ.inv.app ((g X).obj A₀) := by
    unfold forgetSectionsIso
    simp only [Iso.trans_hom,NatTrans.comp_app,Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app,Functor.whiskerRight_app,NatIso.ofComponents_hom_app,Iso.refl_hom,Category.id_comp]
    rfl
  have hn : (Γ₀ X).map h ≫ σ.hom.app ((K₀ X U).obj.X n) =
      σ.hom.app ((g X).obj A₀) ≫ (ev X).map h := σ.hom.naturality h
  have hi : σ.inv.app ((g X).obj A₀) ≫ σ.hom.app ((g X).obj A₀) = 𝟙 _ :=
    (σ.app ((g X).obj A₀)).inv_hom_id
  change (((complexUnderlyingGlobalCochainsIso X (K X U)).hom.hom.f n ≫ (Γ₀ X).map h) ≫
    σ.hom.app ((K₀ X U).obj.X n)) = UC.map b ≫ (ev X).map h
  erw [h₁,h₂,Category.assoc,Category.assoc,hn,reassoc_of% hi] <;> rfl

/-- On integer cochains, the comparison is the extension of the same
forgetful map on the original supported sections. -/
theorem complexSupportGlobalCochainsUnderlyingIso_extend :
    (complexSupportGlobalCochainsUnderlyingIso X U).hom.hom ≫
        (mapExtendCanonicalIso (ev X) (Oₙ X U) E).hom =
      F.map (complexSupportGlobalCochainsExtendIso X U).hom ≫
        (mapExtendCanonicalIso UC (csect X U) E).hom ≫
        extendMap (supportedSectionsUnderlyingIso X U ⊤).hom E := by
  letI : (evC X).PreservesZeroMorphisms := evCZero X
  let L := Cₙ X U
  let M := Oₙ X U
  let u := sheafForget X
  let a := ev X
  let b := evC X
  let v := (NatIso.mapHomologicalComplex (bΓ X) (.up ℤ)).hom.app (K X U).obj
  let s := supportedForgetCochainIso U (sheafifiedCochainComplex (singularPresheafComplex k X))
  let p := (mapExtendCanonicalIso u L E).hom
  let q := (mapExtendCanonicalIso a M E).hom
  let q' := (mapExtendCanonicalIso a ((u.mapHomologicalComplex (.up ℕ)).obj L) E).hom
  let s₀ := (a.mapHomologicalComplex (.up ℕ)).map s.hom
  let b₀ := (mapExtendCanonicalIso b L E).hom
  let uc₀ := (mapExtendCanonicalIso UC (csect X U) E).hom
  have h₀ : (forgetSupportComplexIso X U).hom.hom = p ≫ extendMap s.hom E := rfl
  have hs : (supportedSectionsUnderlyingIso X U ⊤).hom = s₀ := rfl
  have h₁ : (az X).map (extendMap s.hom E) ≫ q = q' ≫ extendMap s₀ E :=
    mapExtendCanonicalIso_naturality a _ E s.hom
  have h₂ : (az X).map p ≫ q' = F.map b₀ ≫ uc₀ := by
    calc
      _ = (mapExtendCanonicalIso (u ⋙ a) L E).hom := (mapExtendCanonicalIso_comp u a L).symm
      _ = (mapExtendCanonicalIso (b ⋙ UC) L E).hom := rfl
      _ = _ := mapExtendCanonicalIso_comp b UC L
  rw [complexSupportGlobalCochainsUnderlyingIso_hom,h₀,Functor.map_comp,hs]
  change (F.map v ≫ (az X).map p ≫ (az X).map (extendMap s.hom E)) ≫ q =
    F.map (v ≫ b₀) ≫ uc₀ ≫ extendMap s₀ E
  simp only [Category.assoc, Functor.map_comp]
  rw [h₁, ← Category.assoc ((az X).map p), h₂]
  simp only [Category.assoc]

private theorem complexSupportGlobalCochainsUnderlyingIso_homology (n : ℕ) :
    ((CW X U).sc (n : ℤ) |>.mapHomologyIso UC).inv ≫
      homologyMap (complexSupportGlobalCochainsUnderlyingIso X U).hom.hom (n : ℤ) ≫
        homologyMap (mapExtendCanonicalIso (ev X) (Oₙ X U) E).hom (n : ℤ) ≫
        ((((ev X).mapHomologicalComplex (.up ℕ)).obj (Oₙ X U)).extendHomologyIso E (j := n) rfl).hom =
    UC.map (homologyMap (complexSupportGlobalCochainsExtendIso X U).hom (n : ℤ) ≫
      ((csect X U).extendHomologyIso E (j := n) rfl).hom) ≫
      ((csect X U).sc n |>.mapHomologyIso UC).inv ≫ homologyMap (supportedSectionsUnderlyingIso X U ⊤).hom n := by
  let Z := csect X U
  let Z' := ((ev X).mapHomologicalComplex (.up ℕ)).obj (Oₙ X U)
  let ZA := (UC.mapHomologicalComplex (.up ℕ)).obj Z
  let c := (complexSupportGlobalCochainsExtendIso X U).hom
  let a := (mapExtendCanonicalIso (ev X) (Oₙ X U) E).hom
  let k := (mapExtendCanonicalIso UC Z E).hom
  let v := (complexSupportGlobalCochainsUnderlyingIso X U).hom.hom
  let f := (supportedSectionsUnderlyingIso X U ⊤).hom
  let H₀ := ((CW X U).sc (n : ℤ)).mapHomologyIso UC
  let H₁ := ((Z.extend E).sc (n : ℤ)).mapHomologyIso UC
  let H₂ := (Z.sc n).mapHomologyIso UC
  let e₀ := Z.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl
  let e₁ := ZA.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl
  let e₂ := Z'.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl
  have h₀ : H₀.inv ≫ homologyMap (F.map c) (n : ℤ) = UC.map (homologyMap c (n : ℤ)) ≫ H₁.inv := by
    apply (cancel_mono H₁.hom).mp
    have h : homologyMap (F.map c) (n : ℤ) ≫ H₁.hom =
        H₀.hom ≫ UC.map (homologyMap c (n : ℤ)) :=
      ShortComplex.mapHomologyIso_hom_naturality
        ((shortComplexFunctor C (.up ℤ) (n : ℤ)).map c) UC
    erw [Category.assoc,h,H₀.inv_hom_id_assoc,Category.assoc,H₁.inv_hom_id] <;> rfl
  have h₁ : H₁.inv ≫ homologyMap k (n : ℤ) ≫ e₁.hom = UC.map e₀.hom ≫ H₂.inv := by
    apply (cancel_mono H₂.hom).mp
    have h : homologyMap k (n : ℤ) ≫ e₁.hom ≫ H₂.hom = H₁.hom ≫ UC.map e₀.hom :=
      mapExtend_homology UC Z E (n := n) (m := (n : ℤ)) rfl
    simp only [Category.assoc,h,H₁.inv_hom_id_assoc,H₂.inv_hom_id]
    erw [Category.comp_id]
  have h₂ : homologyMap (extendMap f E) (n : ℤ) ≫ e₂.hom = e₁.hom ≫ homologyMap f n :=
    extendHomologyIso_hom_naturality f E (j := n) (j' := (n : ℤ)) rfl
  have h₃ : homologyMap v (n : ℤ) ≫ homologyMap a (n : ℤ) =
      homologyMap (F.map c) (n : ℤ) ≫ homologyMap k (n : ℤ) ≫ homologyMap (extendMap f E) (n : ℤ) := by
    rw [← homologyMap_comp,← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun j => homologyMap j (n : ℤ)) (complexSupportGlobalCochainsUnderlyingIso_extend X U)
  change H₀.inv ≫ homologyMap v (n : ℤ) ≫ homologyMap a (n : ℤ) ≫ e₂.hom =
    UC.map (homologyMap c (n : ℤ) ≫ e₀.hom) ≫ H₂.inv ≫ homologyMap f n
  rw [reassoc_of% h₃, h₂, reassoc_of% h₀, reassoc_of% h₁, UC.map_comp, Category.assoc]

/-- The support section readout agrees over the original complex modules
and after forgetting scalars. -/
theorem complexRelativeSupportSectionComparison_underlying (n : ℕ) :
    UC.map (complexRelativeSectionsCohomologyIso X U n).hom ≫
      ((csect X U).sc n |>.mapHomologyIso UC).inv ≫ homologyMap (supportedSectionsUnderlyingIso X U ⊤).hom n =
    (complexRelativeSupportGlobalUnderlyingIso X U (n : ℤ)).hom ≫
      (additiveSupportSectionComparison X U ℂ n).hom := by
  letI : (evC X).PreservesZeroMorphisms := evCZero X
  let h := DerivedCategory.Plus.homologyFunctor C (n : ℤ)
  let h₀ := DerivedCategory.Plus.homologyFunctor B (n : ℤ)
  let Q₀ := DerivedCategory.Plus.Q (C := B)
  let u := h.map ((Γ X).rightDerivedFunctorPlusUnit.app (K X U))
  let : IsIso u := complexGlobalUnit_homology_isIso_of_additive_unit X (K X U) n
    (complexRelative_additive_unit X U)
  apply (cancel_epi (UC.map u)).mp
  let c := (complexSupportGlobalCochainsExtendIso X U).hom
  let t := (complexRelativeSectionsCohomologyIso X U n)
  let s := (additiveSupportSectionComparison X U ℂ n)
  let w := (complexRelativeSupportGlobalUnderlyingIso X U (n : ℤ)).hom
  let e := ((csect X U).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl).hom
  let v := (complexSupportGlobalCochainsUnderlyingIso X U).hom
  let m := homologyMap (mapExtendCanonicalIso (ev X) (Oₙ X U) E).hom (n : ℤ)
  let n₀ := (((ev X).mapHomologicalComplex (.up ℕ)).obj (Oₙ X U)).extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl
  let F₀ := DerivedCategory.homologyFunctorFactors C (n : ℤ)
  let F₁ := DerivedCategory.homologyFunctorFactors B (n : ℤ)
  let d := ((csect X U).sc n).mapHomologyIso UC
  let b := homologyMap (supportedSectionsUnderlyingIso X U ⊤).hom n
  have hC : u ≫ t.hom = F₀.hom.app (CW X U) ≫ homologyMap c (n : ℤ) ≫ e := by
    change u ≫ (asIso u).inv ≫ _ = _
    have hi : u ≫ (asIso u).inv = 𝟙 _ := (asIso u).hom_inv_id
    erw [reassoc_of% hi]
    change F₀.hom.app (CW X U) ≫ homologyMap _ (n : ℤ) ≫ homologyMap _ (n : ℤ) ≫ e = _
    erw [← homologyMap_comp_assoc] <;> rfl
  have hA := additiveSupportSectionComparison_unit X U ℂ n
  dsimp only at hA
  have hU := complexRelativeSupportGlobalUnderlyingIso_unit X U (n : ℤ)
  dsimp only at hU
  let W := (Γ X).mapCochainComplexPlus.obj (K X U)
  let z := @asIso _ _ _ _ (UC.rightDerivedFunctorPlusUnit.app W)
    (isIso_rightDerivedUnit_of_exact UC W)
  let r := (derivedExactCohomologyNatIso UC (n : ℤ)).inv.app ((DerivedCategory.Plus.Q (C := C)).obj W)
  have hRN := derivedExactCohomologyNatIso_inv_app_unit_readout UC W (n : ℤ)
  dsimp only at hRN
  have hV : h₀.map (Q₀.map v) ≫ F₁.hom.app (AW X U) =
      F₁.hom.app (UC.mapCochainComplexPlus.obj W).obj ≫ homologyMap v.hom (n : ℤ) :=
    F₁.hom.naturality v.hom
  change UC.map u ≫ UC.map t.hom ≫ d.inv ≫ b = UC.map u ≫ w ≫ s.hom
  rw [← UC.map_comp_assoc, hC, reassoc_of% hU]
  simp only [Functor.map_comp,Category.assoc]
  erw [hA, reassoc_of% hV]
  have hr : r ≫ h₀.map z.inv ≫ F₁.hom.app (UC.mapCochainComplexPlus.obj W).obj =
      UC.map (F₀.hom.app (CW X U)) ≫ ((CW X U).sc (n : ℤ) |>.mapHomologyIso UC).inv := hRN
  erw [reassoc_of% hr]
  apply congrArg (UC.map (F₀.hom.app (CW X U)) ≫ ·)
  change UC.map (homologyMap c (n : ℤ)) ≫ UC.map e ≫ d.inv ≫ b =
    ((CW X U).sc (n : ℤ) |>.mapHomologyIso UC).inv ≫ homologyMap v.hom (n : ℤ) ≫ m ≫ n₀.hom
  rw [← UC.map_comp_assoc]
  exact (complexSupportGlobalCochainsUnderlyingIso_homology X U n).symm

/-- The relative Betti readout is the same literal sheafification
comparison before and after passing to additive global support. -/
theorem complexRelativeBettiToSupportedGlobal_underlying (n : ℕ) :
    UC.map (complexRelativeBettiToSupportedGlobal X U n).hom ≫
      (complexRelativeSupportGlobalUnderlyingIso X U (n : ℤ)).hom =
    (relativeBettiToDerivedSingularSupport X U ℂ n).hom := by
  let R := relativeSingularCochains k (TopCat.of (⊤ : Opens X)) (V X U)
  let f := SupportedRelativeMap.relativeToSupportedSheafSections k X U ⊤
  let g := (supportedSectionsUnderlyingIso X U ⊤).hom
  let q := relativeToAdditiveSupport X U ⊤ ℂ
  let b := (R.sc n).mapHomologyIso UC
  let d := ((csect X U).sc n).mapHomologyIso UC
  let e := complexRelativeSectionsCohomologyIso X U n
  let a := additiveSupportSectionComparison X U ℂ n
  let s := complexRelativeSupportGlobalUnderlyingIso X U (n : ℤ)
  let G := UC.mapHomologicalComplex (.up ℕ)
  have h₀ :
      UC.map (homologyMap f n) ≫ d.inv = b.inv ≫ homologyMap (G.map f) n := by
    have hh : homologyMap (G.map f) n ≫ d.hom = b.hom ≫ UC.map (homologyMap f n) :=
      ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor C (.up ℕ) n).map f) UC
    apply (cancel_mono d.hom).mp
    simp only [Category.assoc,d.inv_hom_id,hh,b.inv_hom_id_assoc]
    erw [Category.comp_id]
  have h₁ : homologyMap (G.map f) n ≫ homologyMap g n = homologyMap q n := by
    rw [← homologyMap_comp]
    exact congrArg (fun h => homologyMap h n) (relativeToSupportedSheafSections_underlying X U ⊤)
  have h₂ : UC.map e.hom ≫ d.inv ≫ homologyMap g n = s.hom ≫ a.hom :=
    complexRelativeSupportSectionComparison_underlying X U n
  have h₃ : (relativeBettiToDerivedSingularSupport X U ℂ n).hom = b.inv ≫ homologyMap q n ≫ a.inv := rfl
  apply (cancel_mono a.hom).mp
  rw [h₃]
  change (UC.map (homologyMap f n ≫ e.inv) ≫ s.hom) ≫ a.hom =
    (b.inv ≫ homologyMap q n ≫ a.inv) ≫ a.hom
  rw [UC.map_comp]
  simp only [Category.assoc,a.inv_hom_id,Category.comp_id]
  have hG : UC.map e.inv ≫ UC.map e.hom = 𝟙 _ := (UC.mapIso e).inv_hom_id
  erw [← h₂, reassoc_of% hG, reassoc_of% h₀,h₁]
  erw [Category.comp_id]

#print axioms complexRelativeBettiToSupportedGlobal_underlying
#print axioms complexRelativeSupportSectionComparison_underlying
#print axioms complexSupportGlobalCochainsUnderlyingIso_extend
#print axioms complexRelativeSupportGlobalUnderlyingIso_unit
#print axioms complexRelativeSupportUnderlyingIso
#print axioms complexRelativeSupportGlobalUnderlyingIso

#print axioms complexRelativeBettiToSupportedGlobal

end
end MumfordUpstream.ComplexRegularSupportLine
