import MumfordUpstream.CurveSurfaceDerivedGlobal
import MumfordUpstream.RationalOpenGlobalRectangle

/-! # The native global Betti map on the fixed injective total-space model -/

namespace MumfordUpstream.CurveBettiTotalComparison

open CategoryTheory Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open MumfordUpstream.CurveBettiGlobalComparison MumfordUpstream.CurveBettiCochainModel
open MumfordUpstream.CurveSurfaceDerivedGlobal MumfordUpstream.RationalOpenGlobalRectangle
open OAI.AlgebraicTopology.Cohomology.Singular
open HomologicalComplex
open Mumford.RationalOpenCochainComparison
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : (Γ S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) R).isRightAdjoint
local instance (S : TopCat.{0}) : (Γ S).Additive := Functor.additive_of_preserves_binary_products _
local instance {X S : TopCat.{0}} (f : X ⟶ S) : (rationalSheafPushforward f).Additive where map_add := rfl

private abbrev Qm := DerivedCategory.Plus.Q (C := R)
private abbrev Qs (S : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves S)

variable {X S : TopCat.{0}} (f : X ⟶ S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

private abbrev M := ofInjectiveResolution X I
private abbrev L := (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj (M I).terms
private abbrev A := mapCochainComplexPlusCompNatIso (rationalSheafPushforward f) (Γ S)
  (rationalGlobalSections_pushforwardIso f)

/-- The cochain representative of the native comparison after moving
global sections to the fixed injective model on the total space. -/
def totalBettiCochainMap := bettiGlobalSectionMap f ≫
  (Γ S).mapCochainComplexPlus.map (bettiToPushComplex f I) ≫ (A f).hom.app (L I)

/-- The comparison after pushing to the total space is normalized by the
same resolution map and the genuine derived global-sections unit. -/
theorem nativeBettiGlobalIso_total_model :
    (nativeBettiGlobalIso f I).hom ≫ (derivedSections_pushforwardIso f).hom.app (constantRationalComplex X) =
      Qm.map (totalBettiCochainMap f I) ≫ (Γ X).rightDerivedFunctorPlusUnit.app (L I) ≫
        (ΓD X).map (M I).resolve.hom := by
  let J := bettiPlusComplex f
  let P := pushedComplex f (M I)
  let w := bettiToPushComplex f I
  let a := bettiGlobalSectionMap f
  let u := (Γ S).rightDerivedFunctorPlusUnit
  let uX := (Γ X).rightDerivedFunctorPlusUnit
  let b := (rationalSheafPushforward f).rightDerivedFunctorPlusUnit.app (L I)
  let c := (M I).resolve.hom
  let K := Qs X
  let F := derivedRationalPushforward f
  let e := derivedSections_pushforwardIso f
  have h₁ : (nativeBettiGlobalIso f I).hom =
      Qm.map a ≫ u.app J ≫ (ΓD S).map ((Qs S).map w) ≫ (ΓD S).map b ≫ (ΓD S).map (F.map c) := by
    change (bettiGlobalToDerived f ≫ (ΓD S).map (bettiDerivedImageIso f I).hom) = _
    rw [bettiDerivedImageIso_hom]
    change (Qm.map a ≫ u.app J) ≫ (ΓD S).map ((Qs S).map w ≫ (b ≫ F.map c)) = _
    simp only [Functor.map_comp, Category.assoc]
  have h₂ := u.naturality w
  change Qm.map ((Γ S).mapCochainComplexPlus.map w) ≫ u.app P =
    u.app J ≫ (ΓD S).map ((Qs S).map w) at h₂
  have h₃ : (ΓD S).map (F.map c) ≫ e.hom.app (constantRationalComplex X) =
      e.hom.app (K.obj (L I)) ≫ (ΓD X).map c := e.hom.naturality c
  have h₄ := derivedSections_pushforwardIso_unit f (L I)
  change u.app P ≫ (ΓD S).map b ≫ e.hom.app (K.obj (L I)) = Qm.map ((A f).hom.app (L I)) ≫ uX.app (L I) at h₄
  rw [h₁]
  simp only [Category.assoc]
  rw [h₃, ← reassoc_of% h₂, reassoc_of% h₄]
  simp only [totalBettiCochainMap, Functor.map_comp, Category.assoc]
  rfl

#print axioms nativeBettiGlobalIso_total_model

private abbrev E := ComplexShape.embeddingUpNat
private abbrev G (X : TopCat.{0}) := rationalSheafSections (⊤ : Opens X)
private abbrev push := rationalSheafPushforward f
private abbrev CF := CochainComplex.Plus.ι R
local instance (X : TopCat.{0}) : (G X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) :
    ((sheafSections (Opens.grothendieckTopology X) R).obj (Opposite.op ⊤)).Additive :=
  ⟨by intros; rfl⟩

/-- On the whole total space the normalized sheaf comparison uses
the same comparison with the ambient injective resolution as the
absolute Betti comparison. -/
theorem totalBettiCochainMap_absolute :
    totalBettiCochainMap f I ≫ (sectionsExtendIso I.cocomplex).hom =
      ⟨extendMap (openToInjective I (⊤ : Opens X)) E⟩ := by
  let J := bettiSheafComplex f
  let M := ((push f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let v := bettiToPushModel f I
  let H (A : TopCat.{0}) : (Γ A).mapHomologicalComplex (.up ℤ) ≅
      (G A).mapHomologicalComplex (.up ℤ) :=
    NatIso.mapHomologicalComplex (show Γ A ≅ G A from rationalGlobalSections_topIso A) (.up ℤ)
  let k := mapExtendCanonicalIso (push f) I.cocomplex E
  let a := (A f).hom.app (L I)
  let u := (sectionsExtendIso J)
  let z := (sectionsExtendIso I.cocomplex)
  let K := (Γ S).mapHomologicalComplex (.up ℤ)
  let P := (G S).mapHomologicalComplex (.up ℤ)
  have hv : (CochainComplex.Plus.ι (RationalSheaves S)).map (bettiToPushComplex f I) =
      extendMap v E ≫ k.inv := by
    unfold bettiToPushComplex
    rw [Functor.map_comp]
    change extendMap v E ≫ _ = _
    congr 1
    exact (CochainComplex.Plus.ι (RationalSheaves S)).map_preimage _
  have hU : CF.map u.inv = (mapExtendCanonicalIso (G S) J E).inv ≫ (H S).inv.app (J.extend E) := by
    let a₀ := CF.mapIso u
    let b₀ := (H S).app (J.extend E) ≪≫ mapExtendCanonicalIso (G S) J E
    have h₀ : a₀.hom = b₀.hom := sectionsExtendIso_map_hom _
    exact congrArg Iso.inv (Iso.ext h₀)
  have ha : (CF.map a) ≫ (H X).hom.app (I.cocomplex.extend E) =
      (H S).hom.app ((push f).mapHomologicalComplex (.up ℤ) |>.obj (I.cocomplex.extend E)) := by
    change a.hom ≫ (H X).hom.app (L I).obj =
      (H S).hom.app (((push f).mapHomologicalComplex (.up ℤ)).obj (L I).obj)
    apply HomologicalComplex.Hom.ext
    funext n
    change ((A f).hom.app (L I)).hom.f n ≫
      (rationalGlobalSections_topIso X).hom.app ((L I).obj.X n) =
      (rationalGlobalSections_topIso S).hom.app ((push f).obj ((L I).obj.X n))
    simp only [mapCochainComplexPlusCompNatIso_hom_f]
    change (_ ≫ (rationalGlobalSections_topIso X).inv.app _) ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id_app,Category.comp_id]
    rfl
  have hcomp :
      P.map k.inv ≫ (mapExtendCanonicalIso (G X) I.cocomplex E).hom =
        (mapExtendCanonicalIso (G S) M E).hom := by
    apply (cancel_epi (P.map k.hom)).mp
    rw [← Category.assoc, ← P.map_comp, k.hom_inv_id, P.map_id, Category.id_comp]
    apply HomologicalComplex.Hom.ext
    funext n
    change (mapExtendCanonicalIso (G X) I.cocomplex E).hom.f n =
      (G S).map (k.hom.f n) ≫ (mapExtendCanonicalIso (G S) M E).hom.f n
    change (mapExtendCanonicalXIso (G X) I.cocomplex (E.r n)).hom =
      (G S).map (mapExtendCanonicalXIso (push f) I.cocomplex (E.r n)).hom ≫
        (mapExtendCanonicalXIso (G S) M (E.r n)).hom
    cases h : E.r n with
    | some n =>
      simp only [mapExtendCanonicalXIso,Iso.refl_hom,extend.X]
      exact ((Category.comp_id _).trans ((G S).map_id ((push f).obj (I.cocomplex.X n)))).symm
    | none =>
      apply (Limits.isZero_zero _).eq_of_tgt
  apply CF.map_injective
  have ha₂ : (CF.map a) ≫ CF.map z.hom =
      (H S).hom.app (((push f).mapHomologicalComplex (.up ℤ)).obj (I.cocomplex.extend E)) ≫
        (mapExtendCanonicalIso (G X) I.cocomplex E).hom := by
    rw [sectionsExtendIso_map_hom, ← Category.assoc]
    exact congrArg (· ≫ (mapExtendCanonicalIso (G X) I.cocomplex E).hom) ha
  simp only [totalBettiCochainMap,bettiGlobalSectionMap,Functor.map_comp,Category.assoc]
  change extendMap (bettiSectionMap f ⊤) E ≫ CF.map u.inv ≫
    K.map ((CochainComplex.Plus.ι (RationalSheaves S)).map (bettiToPushComplex f I)) ≫
      CF.map a ≫ CF.map z.hom = _
  rw [hv,hU,ha₂,K.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (H S).hom.naturality k.inv, reassoc_of% (H S).hom.naturality (extendMap v E)]
  let θ := (H S).app (J.extend E)
  change extendMap (bettiSectionMap f ⊤) E ≫ (mapExtendCanonicalIso (G S) J E).inv ≫
    θ.inv ≫ θ.hom ≫ P.map (extendMap v E) ≫ P.map k.inv ≫
      (mapExtendCanonicalIso (G X) I.cocomplex E).hom = _
  rw [Iso.inv_hom_id_assoc]
  rw [hcomp, mapExtendCanonicalIso_naturality,
    Iso.inv_hom_id_assoc, ← extendMap_comp,bettiSectionMap_toPushModel]
  rfl

#print axioms totalBettiCochainMap_absolute

end

end MumfordUpstream.CurveBettiTotalComparison
