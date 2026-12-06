import MumfordUpstream.DerivedRestrictionAdjunction
import MumfordUpstream.DerivedCompositeShift
import OAI.AlgebraicGeometry.Comparison.Betti.DisjointDerivedHom

/-! Pullback of derived global sections along the actual continuous map. -/

namespace MumfordUpstream.ComplexDerivedGlobalRestriction

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedRestrictionAdjunction MumfordUpstream.DerivedCompositeShift
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev V := ModuleCat.{0} ℂ
private abbrev S := ConstantSheafSections.ComplexSheaves
abbrev sections (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) V

local instance sectionsAdditive (X : TopCat.{0}) : (sections X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) V).right_adjoint_additive
local instance sectionsSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (S X) :=
  HasDerivedCategory.standard _
local instance sectionsVectorDerived : HasDerivedCategory.{1} V := HasDerivedCategory.standard _

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

abbrev inverse := TopologicalSheafPullback.sheafInverseImage f
abbrev direct := TopologicalSheafPullback.sheafDirectImage f

variable (L₀ : S Y ⥤ S X) [L₀.Additive] [PreservesFiniteLimits L₀] [PreservesFiniteColimits L₀]
  (adj₀ : L₀ ⊣ direct f)

private def topIso (X : TopCat.{0}) :
    sections X ≅ (sheafSections (Opens.grothendieckTopology X) V).obj (op ⊤) :=
  Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop

def directSectionsIso : direct f ⋙ sections Y ≅ sections X :=
  Functor.isoWhiskerLeft (direct f) (topIso Y) ≪≫ Iso.refl _ ≪≫ (topIso X).symm

private abbrev cn (T : TopCat.{0}) := ConstantSheafSections.standardConstantSheaf T
abbrev constantGlobalUnit (T : TopCat.{0}) : ModuleCat.of ℂ ℂ ⟶ (sections T).obj (cn T) :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) V).unit.app (ModuleCat.of ℂ ℂ)

/-- On constant coefficients use the isomorphism induced by the specified
pullback adjunction. -/
def sectionsConstantPullbackIso : L₀.obj (cn Y) ≅ cn X := by
  let a := constantSheafAdj (Opens.grothendieckTopology Y) V (isTerminalTop : IsTerminal (⊤ : Opens Y))
  let b := constantSheafAdj (Opens.grothendieckTopology X) V
    (show IsTerminal ((Opens.map f).obj (⊤ : Opens Y)) from isTerminalTop)
  exact ((a.comp adj₀).leftAdjointUniq b).app (ModuleCat.of ℂ ℂ)

def sectionsPullback (A : S Y) : (sections Y).obj A ⟶ (sections X).obj (L₀.obj A) :=
  (sections Y).map (adj₀.unit.app A) ≫ (directSectionsIso f).hom.app (L₀.obj A)

/-- The constant comparison takes the global constant section one to
the same section on the source, by the actual sheaf adjunction. -/
theorem constantSectionsPullback_unit :
    constantGlobalUnit Y ≫ sectionsPullback f L₀ adj₀ (cn Y) ≫
      (sections X).map (sectionsConstantPullbackIso f L₀ adj₀).hom = constantGlobalUnit X := by
  unfold sectionsPullback
  let u := ModuleCat.of ℂ ℂ
  let a := constantSheafAdj (Opens.grothendieckTopology Y) V (isTerminalTop : IsTerminal (⊤ : Opens Y))
  let b := constantSheafAdj (Opens.grothendieckTopology X) V
    (show IsTerminal ((Opens.map f).obj (⊤ : Opens Y)) from isTerminalTop)
  let d := adj₀.unit.app (cn Y)
  let e := sectionsConstantPullbackIso f L₀ adj₀
  let H := (sheafSections (Opens.grothendieckTopology X) V).obj (op ⊤)
  let G := (sheafSections (Opens.grothendieckTopology Y) V).obj (op ⊤)
  let k := (topIso X).app (L₀.obj (cn Y))
  have hY : constantGlobalUnit Y ≫ (topIso Y).hom.app (cn Y) = a.unit.app u :=
    Adjunction.unit_rightAdjointUniq_hom_app _ a u
  have hX : constantGlobalUnit X ≫ (topIso X).hom.app (cn X) = b.unit.app u :=
    Adjunction.unit_rightAdjointUniq_hom_app _ b u
  have h := Adjunction.unit_leftAdjointUniq_hom_app (a.comp adj₀) b u
  rw [Adjunction.comp_unit_app] at h
  change a.unit.app u ≫ G.map d ≫ H.map e.hom = b.unit.app u at h
  have hd : (sections Y).map d ≫ (topIso Y).hom.app ((direct f).obj (L₀.obj (cn Y))) =
      (topIso Y).hom.app (cn Y) ≫ G.map d := (topIso Y).hom.naturality d
  have he : (sections X).map e.hom ≫ (topIso X).hom.app (cn X) = k.hom ≫ H.map e.hom :=
    (topIso X).hom.naturality e.hom
  have hcomp : (directSectionsIso f).hom.app (L₀.obj (cn Y)) =
      (topIso Y).hom.app ((direct f).obj (L₀.obj (cn Y))) ≫ k.inv := by
    change _ ≫ 𝟙 _ ≫ k.inv = _
    exact congrArg (_ ≫ ·) (Category.id_comp k.inv)
  apply (cancel_mono ((topIso X).hom.app (cn X))).mp
  rw [hcomp]
  simp only [Category.assoc]
  rw [he]
  simp only [Category.assoc,k.inv_hom_id_assoc]
  rw [reassoc_of% hd,reassoc_of% hY,h,hX]

def derivedDirectSectionsIso :
    (direct f).rightDerivedFunctorPlus ⋙ (sections Y).rightDerivedFunctorPlus ≅
      (sections X).rightDerivedFunctorPlus :=
  (rightDerivedCompositionIsoOfPreservesInjectives (direct f) (sections Y)).symm ≪≫
    rightDerivedNatIso (directSectionsIso f)

/-- Pulling back a derived class is adjoint to the original map of
sheaves and uses the canonical derived sections comparison. -/
def derivedSectionsPullback :
    (sections Y).rightDerivedFunctorPlus ⟶
      L₀.rightDerivedFunctorPlus ⋙ (sections X).rightDerivedFunctorPlus := by
  let Γ := (sections Y).rightDerivedFunctorPlus
  let P := L₀.rightDerivedFunctorPlus
  let J := (direct f).rightDerivedFunctorPlus
  let η := (exactLeftDerivedAdjunction L₀ (direct f) adj₀).unit
  exact (Functor.leftUnitor Γ).inv ≫ Functor.whiskerRight η Γ ≫
    (Functor.associator P J Γ).hom ≫ Functor.whiskerLeft P (derivedDirectSectionsIso f).hom

theorem derivedSectionsPullback_commShift :
    NatTrans.CommShift (derivedSectionsPullback f L₀ adj₀) ℤ := by
  let : NatTrans.CommShift (exactLeftDerivedAdjunction L₀ (direct f) adj₀).unit ℤ :=
    exactLeftDerivedAdjunction_unit_commShift L₀ (direct f) adj₀
  let : NatTrans.CommShift (derivedDirectSectionsIso f).hom ℤ :=
    rightDerivedCompositeComparison_commShift (direct f) (sections Y) (sections X) (directSectionsIso f)
  unfold derivedSectionsPullback
  infer_instance

@[reassoc]
theorem derivedDirectSectionsIso_unit (L : CochainComplex.Plus (S X)) :
    (sections Y).rightDerivedFunctorPlusUnit.app ((direct f).mapCochainComplexPlus.obj L) ≫
      (sections Y).rightDerivedFunctorPlus.map ((direct f).rightDerivedFunctorPlusUnit.app L) ≫
      (derivedDirectSectionsIso f).hom.app (DerivedCategory.Plus.Q.obj L) =
    DerivedCategory.Plus.Q.map ((mapCochainComplexPlusCompNatIso (direct f) (sections Y)
      (directSectionsIso f)).hom.app L) ≫ (sections X).rightDerivedFunctorPlusUnit.app L := by
  exact rightDerivedCompNatIso_normalized (direct f) (sections Y) (directSectionsIso f)
    (fun K => by
      have (n : ℤ) : Injective (((direct f).mapCochainComplexPlus.obj
          ((InjectiveObject.ι (S X)).mapCochainComplexPlus.obj K)).obj.X n) := by
        change Injective ((direct f).obj (K.obj.X n).obj)
        infer_instance
      exact isIso_rightDerivedUnit_of_injective (sections Y) _) L

/-- The ordinary pullback of sections, represented on bounded-below
cochains by the unit of the sheaf adjunction. -/
def sectionsCochainPullback (K : CochainComplex.Plus (S Y)) :
    (sections Y).mapCochainComplexPlus.obj K ⟶
      (sections X).mapCochainComplexPlus.obj (L₀.mapCochainComplexPlus.obj K) :=
  (sections Y).mapCochainComplexPlus.map ((cochainUnit L₀ (direct f) adj₀).app K) ≫
    (mapCochainComplexPlusCompNatIso (direct f) (sections Y) (directSectionsIso f)).hom.app
      (L₀.mapCochainComplexPlus.obj K)

/-- The comparison on cochains is ordinary restriction in each degree. -/
theorem sectionsCochainPullback_f (K : CochainComplex.Plus (S Y)) (i : ℤ) :
    (sectionsCochainPullback f L₀ adj₀ K).hom.f i = sectionsPullback f L₀ adj₀ (K.obj.X i) := by
  unfold sectionsCochainPullback
  change (sections Y).map (adj₀.unit.app (K.obj.X i)) ≫
    ((mapCochainComplexPlusCompNatIso (direct f) (sections Y) (directSectionsIso f)).hom.app
      (L₀.mapCochainComplexPlus.obj K)).hom.f i = _
  rw [mapCochainComplexPlusCompNatIso_hom_f]
  rfl

/-- Ordinary restrictions are natural before passage to cohomology. -/
theorem sectionsPullback_natural {A B : S Y} (m : A ⟶ B) :
    (sections Y).map m ≫ sectionsPullback f L₀ adj₀ B =
      sectionsPullback f L₀ adj₀ A ≫ (sections X).map (L₀.map m) := by
  have h : m ≫ adj₀.unit.app B = adj₀.unit.app A ≫ (direct f).map (L₀.map m) :=
    adj₀.unit.naturality m
  simp only [sectionsPullback,Category.assoc]
  rw [← (sections Y).map_comp_assoc,h,(sections Y).map_comp]
  simp only [Category.assoc]
  rw [← (directSectionsIso f).hom.naturality (L₀.map m)]
  rfl

/-- Before deriving, the comparison is the pullback of ordinary sections.
This is the normalization used to transport the unit of the constant sheaf. -/
theorem derivedSectionsPullback_cochain (K : CochainComplex.Plus (S Y)) :
    let a := L₀.rightDerivedFunctorPlusUnit.app K
    letI : IsIso a := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact L₀ K
    (sections Y).rightDerivedFunctorPlusUnit.app K ≫
      (derivedSectionsPullback f L₀ adj₀).app (DerivedCategory.Plus.Q.obj K) ≫
        (sections X).rightDerivedFunctorPlus.map (inv a) =
      DerivedCategory.Plus.Q.map (sectionsCochainPullback f L₀ adj₀ K) ≫
        (sections X).rightDerivedFunctorPlusUnit.app (L₀.mapCochainComplexPlus.obj K) := by
  dsimp only
  let ΓY := (sections Y).rightDerivedFunctorPlus
  let ΓX := (sections X).rightDerivedFunctorPlus
  let P := L₀.rightDerivedFunctorPlus
  let J := (direct f).rightDerivedFunctorPlus
  let QY := DerivedCategory.Plus.Q (C := S Y)
  let QX := DerivedCategory.Plus.Q (C := S X)
  let QV := DerivedCategory.Plus.Q (C := V)
  let L := L₀.mapCochainComplexPlus.obj K
  let e := (derivedDirectSectionsIso f).hom
  let a := L₀.rightDerivedFunctorPlusUnit.app K
  let : IsIso a := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact L₀ K
  let η := (exactLeftDerivedAdjunction L₀ (direct f) adj₀).unit.app (QY.obj K)
  let b := (cochainUnit L₀ (direct f) adj₀).app K
  let c := (direct f).rightDerivedFunctorPlusUnit.app L
  have hu : η ≫ J.map (inv a) = QY.map b ≫ c :=
    exactLeftDerivedAdjunction_unit L₀ (direct f) adj₀ K
  have hn : e.app (P.obj (QY.obj K)) ≫ ΓX.map (inv a) =
      ΓY.map (J.map (inv a)) ≫ e.app (QX.obj L) := (e.naturality (inv a)).symm
  have hq : (sections Y).rightDerivedFunctorPlusUnit.app K ≫ ΓY.map (QY.map b) =
      QV.map ((sections Y).mapCochainComplexPlus.map b) ≫
        (sections Y).rightDerivedFunctorPlusUnit.app ((direct f).mapCochainComplexPlus.obj L) :=
    ((sections Y).rightDerivedFunctorPlusUnit.naturality b).symm
  have hθ : (derivedSectionsPullback f L₀ adj₀).app (QY.obj K) = ΓY.map η ≫ e.app (P.obj (QY.obj K)) := by
    simp only [derivedSectionsPullback,NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,
      Functor.associator_hom_app,Functor.leftUnitor_inv_app,Functor.comp_obj,Functor.id_obj,
      Category.id_comp,Category.comp_id]
    rfl
  rw [hθ]
  simp only [Category.assoc]
  rw [hn,← ΓY.map_comp_assoc,hu,ΓY.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((sections Y).rightDerivedFunctorPlusUnit.app K),hq]
  simp only [Category.assoc]
  rw [derivedDirectSectionsIso_unit f L,sectionsCochainPullback,QV.map_comp,Category.assoc]

/-- Cochain adjunction before applying the unit of the derived direct image. -/
def directAdjointCochainMap {K : CochainComplex.Plus (S Y)} {L : CochainComplex.Plus (S X)}
    (m : L₀.mapCochainComplexPlus.obj K ⟶ L) :
    K ⟶ (direct f).mapCochainComplexPlus.obj L :=
  (cochainUnit L₀ (direct f) adj₀).app K ≫ (direct f).mapCochainComplexPlus.map m

/-- The analytic pullback can be computed by the actual map into
direct image on cochains, followed by the canonical derived unit. -/
theorem derivedAdjointCochainMap_global
    {K : CochainComplex.Plus (S Y)} {L : CochainComplex.Plus (S X)}
    (m : L₀.mapCochainComplexPlus.obj K ⟶ L) :
    let QY := DerivedCategory.Plus.Q (C := S Y)
    let QX := DerivedCategory.Plus.Q (C := S X)
    let ΓY := (sections Y).rightDerivedFunctorPlus
    let ΓX := (sections X).rightDerivedFunctorPlus
    let a := L₀.rightDerivedFunctorPlusUnit.app K
    letI : IsIso a := isIso_rightDerivedUnit_of_exact L₀ K
    (derivedSectionsPullback f L₀ adj₀).app (QY.obj K) ≫ ΓX.map (inv a ≫ QX.map m) =
      ΓY.map (QY.map (directAdjointCochainMap f L₀ adj₀ m) ≫
        (direct f).rightDerivedFunctorPlusUnit.app L) ≫ (derivedDirectSectionsIso f).hom.app (QX.obj L) := by
  dsimp only
  let QY := DerivedCategory.Plus.Q (C := S Y)
  let QX := DerivedCategory.Plus.Q (C := S X)
  let ΓY := (sections Y).rightDerivedFunctorPlus
  let ΓX := (sections X).rightDerivedFunctorPlus
  let J := (direct f).rightDerivedFunctorPlus
  let η := (exactLeftDerivedAdjunction L₀ (direct f) adj₀).unit.app (QY.obj K)
  let b := (cochainUnit L₀ (direct f) adj₀).app K
  let a := L₀.rightDerivedFunctorPlusUnit.app K
  let : IsIso a := isIso_rightDerivedUnit_of_exact L₀ K
  let e := (derivedDirectSectionsIso f).hom
  have hu : η ≫ J.map (inv a) =
      QY.map b ≫ (direct f).rightDerivedFunctorPlusUnit.app (L₀.mapCochainComplexPlus.obj K) :=
    exactLeftDerivedAdjunction_unit L₀ (direct f) adj₀ K
  have hn :
      (direct f).rightDerivedFunctorPlusUnit.app (L₀.mapCochainComplexPlus.obj K) ≫ J.map (QX.map m) =
        QY.map ((direct f).mapCochainComplexPlus.map m) ≫ (direct f).rightDerivedFunctorPlusUnit.app L :=
    ((direct f).rightDerivedFunctorPlusUnit.naturality m).symm
  have hθ : (derivedSectionsPullback f L₀ adj₀).app (QY.obj K) =
      ΓY.map η ≫ e.app (L₀.rightDerivedFunctorPlus.obj (QY.obj K)) := by
    simp only [derivedSectionsPullback,NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,
      Functor.associator_hom_app,Functor.leftUnitor_inv_app,Functor.comp_obj,Functor.id_obj,
      Category.id_comp,Category.comp_id]
    rfl
  rw [hθ,Category.assoc,← e.naturality]
  simp only [Functor.comp_map]
  rw [← ΓY.map_comp_assoc,J.map_comp,← Category.assoc,hu,Category.assoc]
  change ΓY.map (QY.map b ≫ (direct f).rightDerivedFunctorPlusUnit.app
      (L₀.mapCochainComplexPlus.obj K) ≫ J.map (QX.map m)) ≫ _ = _
  rw [hn,← Category.assoc,← QY.map_comp]
  rfl

#print axioms derivedSectionsPullback
#print axioms derivedSectionsPullback_commShift
#print axioms derivedDirectSectionsIso_unit
#print axioms derivedSectionsPullback_cochain
#print axioms derivedAdjointCochainMap_global
#print axioms constantSectionsPullback_unit

end
end MumfordUpstream.ComplexDerivedGlobalRestriction
