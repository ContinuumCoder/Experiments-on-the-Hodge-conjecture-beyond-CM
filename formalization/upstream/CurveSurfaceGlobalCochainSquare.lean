import MumfordUpstream.CurveSurfaceOpenCochainSquare
import MumfordUpstream.CurveBettiGlobalComparison
import MumfordUpstream.CochainPlusShiftFunctions

/-! # Derived surface action and whole-base singular cochains -/

namespace MumfordUpstream.CurveSurfaceGlobalCochainSquare

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveBettiGlobalComparison
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.CurveSurfaceOpenCochainSquare
open MumfordUpstream.CochainPlusShiftFunctions MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev eNat := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)

local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) R).isRightAdjoint
local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) :
    ((sheafSections (Opens.grothendieckTopology S) R).obj (op ⊤)).Additive where
  map_add := rfl

private abbrev Γ (S : TopCat.{0}) := rationalGlobalSections S
private abbrev G (S : TopCat.{0}) := rationalSheafSections (⊤ : Opens S)
private abbrev ΓP (S : TopCat.{0}) := (Γ S).mapCochainComplexPlus
private abbrev ΓZ (S : TopCat.{0}) := (Γ S).mapHomologicalComplex (.up ℤ)
private abbrev GZ (S : TopCat.{0}) := (G S).mapHomologicalComplex (.up ℤ)
private abbrev i := CochainComplex.Plus.ι R
private abbrev iS (S : TopCat.{0}) := CochainComplex.Plus.ι (RationalSheaves S)
private abbrev T := shiftFunctor (CochainComplex R ℤ) k
private abbrev Z (S : TopCat.{0}) := CochainComplex (RationalSheaves S) ℤ

private def topEvalIso (S : TopCat.{0}) : ΓZ S ≅ GZ S :=
  NatIso.mapHomologicalComplex (show Γ S ≅ G S from rationalGlobalSections_topIso S) (.up ℤ)

private theorem topEvalIso_shift (S : TopCat.{0}) {A B : Z S} (m : A⟦k⟧ ⟶ B) :
    T.map ((topEvalIso S).inv.app A) ≫ ((ΓZ S).commShiftIso k).inv.app A ≫
      (ΓZ S).map m ≫ (topEvalIso S).hom.app B =
    ((GZ S).commShiftIso k).inv.app A ≫ (GZ S).map m := by
  let a := (topEvalIso S).app A
  let b := (topEvalIso S).app (A⟦k⟧)
  let c := ((ΓZ S).commShiftIso k).app A
  let d := ((GZ S).commShiftIso k).app A
  let e := T.mapIso a
  have hn : (ΓZ S).map m ≫ (topEvalIso S).hom.app B = b.hom ≫ (GZ S).map m :=
    (topEvalIso S).hom.naturality m
  have h : c.hom ≫ e.hom = b.hom ≫ d.hom := by
    apply HomologicalComplex.Hom.ext
    funext n
    change (c.hom.f n) ≫ (T.map a.hom).f n = b.hom.f n ≫ d.hom.f n
    have h₀ : c.hom.f n = 𝟙 _ := Functor.mapHomologicalComplex_commShiftIso_hom_app_f (Γ S) A k n
    have h₁ : d.hom.f n = 𝟙 _ := Functor.mapHomologicalComplex_commShiftIso_hom_app_f (G S) A k n
    simp only [h₀, h₁, Category.id_comp, Category.comp_id]
    rfl
  have h' : e.inv ≫ c.inv ≫ b.hom = d.inv := by
    apply (cancel_epi (c.hom ≫ e.hom)).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc c.hom, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change e.inv ≫ c.inv ≫ (ΓZ S).map m ≫ (topEvalIso S).hom.app B = d.inv ≫ (GZ S).map m
  rw [hn, ← Category.assoc c.inv, ← Category.assoc e.inv, h']

variable {E X C S : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (f : X ⟶ S) (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)
  (γ : (K E).X 4) (hγ : (K E).d 4 5 γ = 0)

private abbrev total {A : TopCat.{0}} (x : A ⟶ S) := K (TopCat.of ((Opens.map x).obj (⊤ : Opens S)))
private abbrev totalPlus {A : TopCat.{0}} (x : A ⟶ S) : CochainComplex.Plus R :=
  ⟨(total x).extend eNat, ⟨0, inferInstance⟩⟩

/-- The actual ordinary surface action on cochains of the whole preimages. -/
def surfaceGlobalPlus : (totalPlus g)⟦k⟧ ⟶ totalPlus f :=
  ⟨(i.commShiftIso k).hom.app (totalPlus g) ≫ openActionShifted P f q g h γ hγ ⊤⟩

private theorem sectionsExtendIso_map_inv {A : TopCat.{0}} (x : A ⟶ S) :
    i.map (sectionsExtendIso (bettiSheafComplex x)).inv =
      (mapExtendCanonicalIso (G S) (bettiSheafComplex x) eNat).inv ≫
        (topEvalIso S).inv.app ((bettiSheafComplex x).extend eNat) := by
  let A₀ := i.mapIso (sectionsExtendIso (bettiSheafComplex x))
  let B₀ := (topEvalIso S).app ((bettiSheafComplex x).extend eNat) ≪≫
    mapExtendCanonicalIso (G S) (bettiSheafComplex x) eNat
  have h₀ : A₀.hom = B₀.hom := sectionsExtendIso_map_hom _
  exact congrArg Iso.inv (Iso.ext h₀)

/-- The square for the chosen bounded-below complexes is exactly the
same square on open singular cochains. -/
theorem globalActionCochainSquare :
    (shiftFunctor (CochainComplex.Plus R) k).map (bettiGlobalSectionMap g) ≫
      ((ΓP S).commShiftIso k).inv.app (bettiPlusComplex g) ≫
        (ΓP S).map (actionPlus P f q g h γ hγ) =
      surfaceGlobalPlus P f q g h γ hγ ≫ bettiGlobalSectionMap f := by
  let ug := bettiGlobalSectionMap g
  let uf := bettiGlobalSectionMap f
  let Ag := sectionsExtendIso (bettiSheafComplex g)
  let Af := sectionsExtendIso (bettiSheafComplex f)
  let Kg := bettiPlusComplex g
  let m := actionPlus P f q g h γ hγ
  let n := surfaceGlobalPlus P f q g h γ hγ
  let c₀ := (i.commShiftIso k).app (totalPlus g)
  let c₁ := (i.commShiftIso k).app ((ΓP S).obj Kg)
  let c₂ := ((ΓP S).commShiftIso k).app Kg
  let c₃ := ((CochainComplex.Plus.ι (RationalSheaves S)).commShiftIso (-4 : ℤ)).app (bettiPlusComplex g)
  let M := c₃.inv ≫ m.hom
  have hm : m.hom = c₃.hom ≫ M := by simp only [M, Iso.hom_inv_id_assoc]
  let A := mapExtendCanonicalIso (G S) (bettiSheafComplex g) eNat
  let B := mapExtendCanonicalIso (G S) (bettiSheafComplex f) eNat
  let a := (topEvalIso S).app Kg.obj
  let b := (topEvalIso S).app (bettiPlusComplex f).obj
  let d := ((ΓZ S).commShiftIso k).app Kg.obj
  have h₁ : i.map ((shiftFunctor _ k).map ug) ≫ c₁.hom = c₀.hom ≫ T.map (i.map ug) :=
    (i.commShiftIso k).hom.naturality ug
  have h₂ : i.map c₂.inv ≫ (ΓZ S).map c₃.hom = c₁.hom ≫ d.inv :=
    mapPlusShift_inverse (Γ S) k Kg
  have h₃ : i.map ug = extendMap (bettiSectionMap g ⊤) eNat ≫ A.inv ≫ a.inv := by
    let e := i.mapIso Ag
    let v := extendMap (bettiSectionMap g ⊤) eNat
    have t : i.map ug ≫ e.hom = v := bettiGlobalSectionMap_normalized g
    have hi : A.inv ≫ a.inv = e.inv := (sectionsExtendIso_map_inv g).symm
    calc
      _ = (i.map ug ≫ e.hom) ≫ e.inv := by
        rw [Category.assoc, e.hom_inv_id]
        exact (Category.comp_id (i.map ug)).symm
      _ = _ := (congrArg (· ≫ e.inv) t).trans (congrArg (v ≫ ·) hi.symm)
  have h₄ : i.map Af.hom = b.hom ≫ B.hom := sectionsExtendIso_map_hom _
  have h₅ : T.map a.inv ≫ d.inv ≫ (ΓZ S).map M ≫ b.hom =
      ((GZ S).commShiftIso k).inv.app Kg.obj ≫ (GZ S).map M :=
    topEvalIso_shift S M
  have h₇ := congrArg (fun z => c₃.inv ≫ z) (actionPlus_hom_eq P f q g h γ hγ)
  change c₃.inv ≫ m.hom = c₃.inv ≫ c₃.hom ≫ _ at h₇
  rw [c₃.inv_hom_id_assoc] at h₇
  apply i.map_injective
  apply (cancel_mono (i.mapIso Af).hom).mp
  simp only [Functor.map_comp, Category.assoc]
  change i.map ((shiftFunctor _ k).map ug) ≫ i.map c₂.inv ≫ (ΓZ S).map m.hom ≫
    i.map Af.hom = n.hom ≫ i.map uf ≫ i.map Af.hom
  rw [hm, Functor.map_comp, h₄]
  have h₂' := congrArg (· ≫ (ΓZ S).map M ≫ b.hom ≫ B.hom) h₂
  simp only [Category.assoc] at h₂' ⊢
  rw [h₂']
  have h₁' := congrArg (· ≫ d.inv ≫ (ΓZ S).map M ≫ b.hom ≫ B.hom) h₁
  simp only [Category.assoc] at h₁' ⊢
  have h₃' := congrArg T.map h₃
  simp only [Functor.map_comp] at h₃'
  rw [h₁', h₃']
  simp only [Category.assoc]
  have h₅' := congrArg (· ≫ B.hom) h₅
  simp only [Category.assoc] at h₅'
  rw [h₅']
  have h₀ : i.map uf ≫ i.map Af.hom = extendMap (bettiSectionMap f ⊤) eNat :=
    bettiGlobalSectionMap_normalized f
  rw [h₄] at h₀
  rw [h₀]
  change c₀.hom ≫ (T.map (extendMap (bettiSectionMap g ⊤) eNat) ≫ T.map A.inv ≫
    ((GZ S).commShiftIso k).inv.app Kg.obj ≫ (GZ S).map (c₃.inv ≫ m.hom) ≫ B.hom) = _
  rw [h₇]
  exact congrArg (c₀.hom ≫ ·) (openActionShifted_square P f q g h γ hγ ⊤)

#print axioms globalActionCochainSquare

end

end MumfordUpstream.CurveSurfaceGlobalCochainSquare
