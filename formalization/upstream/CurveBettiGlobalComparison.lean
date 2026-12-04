import MumfordUpstream.CurveBettiCochainModel
import Mumford.DeligneIntersectionNaturality

/-! # Global sections of the actual Betti cochain model on the base -/

namespace MumfordUpstream.CurveBettiGlobalComparison

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open MumfordUpstream.CurveBettiCochainModel Mumford.RationalOpenCochainComparison
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev E := ComplexShape.embeddingUpNat

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint
local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (X : TopCat.{0}) :
    ((sheafSections (Opens.grothendieckTopology X) Coeff).obj (op ⊤)).Additive where
  map_add := rfl
local instance {X S : TopCat.{0}} (f : X ⟶ S) : (rationalSheafPushforward f).Additive where
  map_add := rfl

private abbrev plus {A : Type*} [Category A] [HasZeroObject A] [Preadditive A] (L : CochainComplex A ℕ) :
    CochainComplex.Plus A := ⟨L.extend E, ⟨0, inferInstance⟩⟩
private abbrev U (S : TopCat.{0}) := (⊤ : Opens S)
private abbrev Γ (S : TopCat.{0}) := rationalGlobalSections S
private abbrev ΓD (S : TopCat.{0}) := derivedRationalGlobalSections S
private abbrev G (S : TopCat.{0}) := rationalSheafSections (U S)
private abbrev Qs (S : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves S)
private abbrev Qm := DerivedCategory.Plus.Q (C := Coeff)
private abbrev C (S : TopCat.{0}) := CochainComplex (RationalSheaves S) ℕ
private abbrev sectionsNat {S : TopCat.{0}} := (G S).mapHomologicalComplex (.up ℕ)

/-- Comparing global sections with actual sections on the top open after
extending the cochain degrees. -/
def sectionsExtendIso {S : TopCat.{0}} (L : C S) :
    (Γ S).mapCochainComplexPlus.obj (plus L) ≅ plus ((sectionsNat (S := S)).obj L) := by
  let e : Γ S ≅ G S := rationalGlobalSections_topIso S
  let a := (NatIso.mapHomologicalComplex e (.up ℤ)).app (L.extend E)
  let b := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (G S) L E
  exact (CochainComplex.Plus.ι Coeff).preimageIso (a ≪≫ b)

private abbrev extendPlus {A : Type*} [Category A] [HasZeroObject A] [Preadditive A]
    {L M : CochainComplex A ℕ} (u : L ⟶ M) : plus L ⟶ plus M := ⟨extendMap u E⟩

theorem sectionsExtendIso_map_hom {S : TopCat.{0}} (L : C S) :
    (CochainComplex.Plus.ι Coeff).map (sectionsExtendIso L).hom =
      ((NatIso.mapHomologicalComplex (show Γ S ≅ G S from rationalGlobalSections_topIso S) (.up ℤ)).app
        (L.extend E)).hom ≫
      (OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (G S) L E).hom := by
  let F := CochainComplex.Plus.ι Coeff
  let e : Γ S ≅ G S := rationalGlobalSections_topIso S
  let a := (NatIso.mapHomologicalComplex e (.up ℤ)).app (L.extend E)
  let b := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (G S) L E
  let j : F.obj ((Γ S).mapCochainComplexPlus.obj (plus L)) ⟶ F.obj (plus ((sectionsNat (S := S)).obj L)) :=
    a.hom ≫ b.hom
  change F.map (F.preimage j) = j
  exact F.map_preimage j

theorem sectionsExtendIso_naturality {S : TopCat.{0}} {L M : C S} (u : L ⟶ M) :
    (Γ S).mapCochainComplexPlus.map (extendPlus u) ≫ (sectionsExtendIso M).hom =
      (sectionsExtendIso L).hom ≫ extendPlus ((sectionsNat (S := S)).map u) := by
  let e : Γ S ≅ G S := rationalGlobalSections_topIso S
  let a := NatIso.mapHomologicalComplex e (.up ℤ)
  let b₀ := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (G S) L E
  let b₁ := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (G S) M E
  let m := ((G S).mapHomologicalComplex (.up ℤ)).map (extendMap u E)
  have h₁ : ((Γ S).mapHomologicalComplex (.up ℤ)).map (extendMap u E) ≫ a.hom.app (M.extend E) =
      a.hom.app (L.extend E) ≫ m := a.hom.naturality _
  have h₂ : m ≫ b₁.hom = b₀.hom ≫ extendMap ((sectionsNat (S := S)).map u) E :=
    OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso_naturality (G S) L E u
  apply (CochainComplex.Plus.ι Coeff).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  rw [sectionsExtendIso_map_hom, sectionsExtendIso_map_hom]
  change ((Γ S).mapHomologicalComplex (.up ℤ)).map (extendMap u E) ≫
      a.hom.app (M.extend E) ≫ b₁.hom =
    (a.hom.app (L.extend E) ≫ b₀.hom) ≫ extendMap ((sectionsNat (S := S)).map u) E
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

variable {X S : TopCat.{0}} (f : X ⟶ S)

private abbrev totalCochains := Basic.singularCochains Q (TopCat.of ((Opens.map f).obj (U S)))

/-- Before deriving, the actual singular cochains map to global sections
through the sheafification unit on the whole base. -/
def bettiGlobalSectionMap : plus (totalCochains f) ⟶ (Γ S).mapCochainComplexPlus.obj (bettiPlusComplex f) :=
  extendPlus (bettiSectionMap f (U S)) ≫ (sectionsExtendIso (bettiSheafComplex f)).inv

/-- Singular cochains of the inverse image of the whole base map into
derived global sections through the actual sheafification and derived units. -/
def bettiGlobalToDerived : Qm.obj (plus (totalCochains f)) ⟶ (ΓD S).obj (bettiDerivedObject f) :=
  Qm.map (bettiGlobalSectionMap f) ≫ (Γ S).rightDerivedFunctorPlusUnit.app (bettiPlusComplex f)

theorem bettiGlobalSectionMap_normalized :
    (CochainComplex.Plus.ι Coeff).map (bettiGlobalSectionMap f) ≫
      (CochainComplex.Plus.ι Coeff).map (sectionsExtendIso (bettiSheafComplex f)).hom =
        extendMap (bettiSectionMap f (U S)) E := by
  let F := CochainComplex.Plus.ι Coeff
  change F.map (extendPlus (bettiSectionMap f (U S)) ≫ (sectionsExtendIso (bettiSheafComplex f)).inv) ≫ _ = _
  rw [← F.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] <;> rfl

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (I : InjectiveResolution (constantRationalSheaf X))

private abbrev modelNat := ((rationalSheafPushforward f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex

private theorem modelNat_injective (n : ℤ) : Injective (((modelNat f I).extend E).X n) := by
  let := rationalPushforward_preservesInjectives f
  by_cases hn : ∃ i : ℕ, (i : ℤ) = n
  · obtain ⟨i, rfl⟩ := hn
    have hi : Injective ((modelNat f I).X i) := by
      let := I.injective i
      change Injective ((rationalSheafPushforward f).obj (I.cocomplex.X i))
      infer_instance
    exact Injective.of_iso ((modelNat f I).extendXIso E (i := i) rfl).symm hi
  · exact ((modelNat f I).isZero_extend_X E n (fun i hi => hn ⟨i, hi⟩)).injective

include I in
/-- The global map is an isomorphism for the actual Betti model. Its
normalization follows from the proved comparison with one injective model. -/
theorem bettiGlobalToDerived_isIso : IsIso (bettiGlobalToDerived f) := by
  let L := bettiSheafComplex f
  let M := modelNat f I
  let v := bettiToPushModel f I
  let η := (Γ S).rightDerivedFunctorPlusUnit
  let a := extendPlus (bettiSectionMap f (U S))
  let b := (sectionsExtendIso L).inv
  let c := (Γ S).mapCochainComplexPlus.map (extendPlus v)
  let d := extendPlus (openToInjective I ((Opens.map f).obj (U S)))
  let e := (sectionsExtendIso M).inv
  have hv : QuasiIso v := bettiToPushModel_quasiIso f I
  have hve : QuasiIso (extendPlus v).hom := (quasiIso_extendMap_iff v E).mpr hv
  let : IsIso ((Qs S).map (extendPlus v)) := Localization.inverts (Qs S)
    (CochainComplex.Plus.quasiIso _) (extendPlus v) hve
  have hQI : QuasiIso (openToInjective I ((Opens.map f).obj (U S))) := openToInjective_quasiIso I _
  have hde : QuasiIso d.hom := (quasiIso_extendMap_iff _ E).mpr hQI
  let : IsIso (Qm.map d) := Localization.inverts Qm (CochainComplex.Plus.quasiIso _) d hde
  have (n : ℤ) : Injective ((plus M).obj.X n) := modelNat_injective f I n
  let : IsIso (η.app (plus M)) := isIso_rightDerivedUnit_of_injective (Γ S) (plus M)
  have hb : b ≫ c = extendPlus ((sectionsNat (S := S)).map v) ≫ e := by
    apply (cancel_mono (sectionsExtendIso M).hom).mp
    have h := sectionsExtendIso_naturality v
    change c ≫ (sectionsExtendIso M).hom = (sectionsExtendIso L).hom ≫ _ at h
    rw [Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hc : (a ≫ b) ≫ c = d ≫ e := by
    rw [Category.assoc, hb, ← Category.assoc]
    congr 1
    apply (CochainComplex.Plus.ι Coeff).map_injective
    change extendMap (bettiSectionMap f (U S)) E ≫ extendMap ((sectionsNat (S := S)).map v) E = _
    rw [← extendMap_comp, bettiSectionMap_toPushModel f I]
    rfl
  have hu := η.naturality (extendPlus v)
  change Qm.map c ≫ η.app (plus M) = η.app (plus L) ≫ (ΓD S).map ((Qs S).map (extendPlus v)) at hu
  have hf : bettiGlobalToDerived f ≫ (ΓD S).map ((Qs S).map (extendPlus v)) =
      Qm.map d ≫ Qm.map e ≫ η.app (plus M) := by
    change (Qm.map (a ≫ b) ≫ η.app (plus L)) ≫ _ = _
    rw [Category.assoc, ← hu, ← Category.assoc, ← Functor.map_comp, hc, Functor.map_comp, Category.assoc]
  apply (isIso_comp_right_iff _ ((ΓD S).map ((Qs S).map (extendPlus v)))).1
  rw [hf]
  exact inferInstanceAs (IsIso (Qm.map d ≫ Qm.map (sectionsExtendIso M).inv ≫ η.app (plus M)))

#print axioms bettiGlobalToDerived_isIso

end

end MumfordUpstream.CurveBettiGlobalComparison
