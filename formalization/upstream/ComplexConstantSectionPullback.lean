import MumfordUpstream.ComplexDerivedGlobalRestriction
import MumfordUpstream.DerivedConstantSectionClass

/-! Evaluating the class of the constant section commutes with topological
restriction and a map of coefficient complexes. -/

namespace MumfordUpstream.ComplexConstantSectionPullback

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open Mumford.DerivedSingleUnit MumfordUpstream.ComplexDerivedGlobalRestriction
open MumfordUpstream.ExactDerivedPlusFullComparison
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.ShiftedHomSquare

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev S := ConstantSheafSections.ComplexSheaves
private abbrev A := ConstantSheafSections.standardConstantSheaf
private abbrev V := ModuleCat.{0} ℂ

local instance (X : TopCat.{0}) : HasDerivedCategory.{1} (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} V := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (sections X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) V).right_adjoint_additive

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

variable (L₀ : S Y ⥤ S X) [L₀.Additive] [PreservesFiniteLimits L₀] [PreservesFiniteColimits L₀]
  (adj₀ : L₀ ⊣ direct f)

private abbrev k := sectionsConstantPullbackIso f L₀ adj₀
private abbrev m := sectionsPullback f L₀ adj₀ (A Y) ≫ (sections X).map (k f L₀ adj₀).hom
private abbrev J (T : TopCat.{0}) := sections T
private abbrev C₀ (T : TopCat.{0}) := singleZero (A T)
private abbrev QV := DerivedCategory.Plus.Q (C := V)
private abbrev HV := DerivedCategory.Plus.homologyFunctor V 0
private abbrev a := exactCochainSingleIso L₀ (k f L₀ adj₀)

private abbrev σ : singleZero ((J Y).obj (A Y)) ⟶ singleZero ((J X).obj (A X)) :=
  ⟨(CochainComplex.singleFunctor V 0).map (m f L₀ adj₀)⟩

private theorem sectionSingleSquare :
    (mapSingleIso (J Y) (A Y) 0).inv ≫ sectionsCochainPullback f L₀ adj₀ (C₀ Y) ≫
      (J X).mapCochainComplexPlus.map (a f L₀ adj₀).hom ≫ (mapSingleIso (J X) (A X) 0).hom = σ f L₀ adj₀ := by
  apply (CochainComplex.Plus.ι V).map_injective
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = 0
  · subst i
    let x := singleObjXSelf (.up ℤ) 0 (A X)
    let y := singleObjXSelf (.up ℤ) 0 (A Y)
    let p := singleObjXSelf (.up ℤ) 0 ((J Y).obj (A Y))
    let q := singleObjXSelf (.up ℤ) 0 ((J X).obj (A X))
    let t := singleObjXSelf (.up ℤ) 0 (L₀.obj (A Y))
    have ha : (a f L₀ adj₀).hom.hom.f 0 = L₀.map y.hom ≫ (k f L₀ adj₀).hom ≫ x.inv := by
      change (((singleMapHomologicalComplex L₀ (.up ℤ) 0).hom.app (A Y)) ≫
        (CochainComplex.singleFunctor (S X) 0).map (k f L₀ adj₀).hom).f 0 = _
      rw [comp_f,singleMapHomologicalComplex_hom_app_self,
        show ((CochainComplex.singleFunctor (S X) 0).map (k f L₀ adj₀).hom).f 0 = t.hom ≫ (k f L₀ adj₀).hom ≫ x.inv
          from single_map_f_self (.up ℤ) 0 (k f L₀ adj₀).hom]
      change L₀.map y.hom ≫ t.inv ≫ t.hom ≫ (k f L₀ adj₀).hom ≫ x.inv = _
      rw [t.inv_hom_id_assoc]
    have hg : (mapSingleIso (J Y) (A Y) 0).inv.hom.f 0 = p.hom ≫ (J Y).map y.inv :=
      singleMapHomologicalComplex_inv_app_self (J Y) (.up ℤ) 0 (A Y)
    have hd : (mapSingleIso (J X) (A X) 0).hom.hom.f 0 = (J X).map x.hom ≫ q.inv :=
      singleMapHomologicalComplex_hom_app_self (J X) (.up ℤ) 0 (A X)
    have hs : (σ f L₀ adj₀).hom.f 0 = p.hom ≫ m f L₀ adj₀ ≫ q.inv := single_map_f_self (.up ℤ) 0 (m f L₀ adj₀)
    change (mapSingleIso (J Y) (A Y) 0).inv.hom.f 0 ≫
      (sectionsCochainPullback f L₀ adj₀ (C₀ Y)).hom.f 0 ≫ (J X).map ((a f L₀ adj₀).hom.hom.f 0) ≫
        (mapSingleIso (J X) (A X) 0).hom.hom.f 0 = (σ f L₀ adj₀).hom.f 0
    rw [hg,sectionsCochainPullback_f,ha,hd,hs]
    simp only [Category.assoc,Functor.map_comp,Functor.mapIso_inv,Functor.mapIso_hom,Iso.map_inv_hom_id_assoc]
    have hn := sectionsPullback_natural f L₀ adj₀ y.inv
    rw [reassoc_of% hn]
    rw [← (J X).map_comp_assoc, ← L₀.map_comp,y.inv_hom_id,L₀.map_id,
      (J X).map_id,Category.id_comp]
  · exact (isZero_single_obj_X (.up ℤ) 0 ((J Y).obj (A Y)) i hi).eq_of_src _ _

private theorem degreeZeroComparison :
    (singleLowestSectionsIso (J Y) (A Y) 0).hom ≫
      HV.map ((derivedSectionsPullback f L₀ adj₀).app (DerivedCategory.Plus.Q.obj (C₀ Y)) ≫
        (J X).rightDerivedFunctorPlus.map (exactPlusSingleIso L₀ (k f L₀ adj₀)).hom) =
      m f L₀ adj₀ ≫ (singleLowestSectionsIso (J X) (A X) 0).hom := by
  let t := L₀.rightDerivedFunctorPlusUnit.app (C₀ Y)
  let : IsIso t := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact L₀ _
  let L := L₀.mapCochainComplexPlus.obj (C₀ Y)
  let R := (J X).rightDerivedFunctorPlus
  let QX := DerivedCategory.Plus.Q (C := S X)
  let v := (a f L₀ adj₀).hom
  let b := sectionsCochainPullback f L₀ adj₀ (C₀ Y)
  let wY := (J Y).rightDerivedFunctorPlusUnit.app (C₀ Y)
  let wX := (J X).rightDerivedFunctorPlusUnit.app (C₀ X)
  let eY := (mapSingleIso (J Y) (A Y) 0).inv
  let eX := (mapSingleIso (J X) (A X) 0).inv
  let ψ := (derivedSectionsPullback f L₀ adj₀).app (DerivedCategory.Plus.Q.obj (C₀ Y))
  have ht : (rightUnitIso L₀).inv.app (C₀ Y) = inv t := by
    apply (cancel_epi t).mp
    exact ((rightUnitIso L₀).app (C₀ Y)).hom_inv_id.trans (IsIso.hom_inv_id t).symm
  have h₀ : (exactPlusSingleIso L₀ (k f L₀ adj₀)).hom = inv t ≫ QX.map v := by
    rw [exactPlusSingleIso_hom,plusCochainComparison,ht]
  have h₁ : wY ≫ ψ ≫ R.map (inv t) = QV.map b ≫ (J X).rightDerivedFunctorPlusUnit.app L :=
    derivedSectionsPullback_cochain f L₀ adj₀ (C₀ Y)
  have h₂ : (J X).rightDerivedFunctorPlusUnit.app L ≫ R.map (QX.map v) =
    QV.map ((J X).mapCochainComplexPlus.map v) ≫ wX := ((J X).rightDerivedFunctorPlusUnit.naturality v).symm
  have h₃ : eY ≫ b ≫ (J X).mapCochainComplexPlus.map v = σ f L₀ adj₀ ≫ eX := by
    apply (cancel_mono (mapSingleIso (J X) (A X) 0).hom).mp
    simp only [Category.assoc]
    exact (sectionSingleSquare f L₀ adj₀).trans (Category.comp_id (σ f L₀ adj₀)).symm |>.trans
      (congrArg (σ f L₀ adj₀ ≫ ·) (mapSingleIso (J X) (A X) 0).inv_hom_id).symm
  let s := DerivedCategory.singleFunctorCompHomologyFunctorIso V 0
  have h₄ : s.inv.app ((J Y).obj (A Y)) ≫ HV.map (QV.map (σ f L₀ adj₀)) =
    m f L₀ adj₀ ≫ s.inv.app ((J X).obj (A X)) := (s.inv.naturality (m f L₀ adj₀)).symm
  rw [singleLowestSectionsIso_hom,singleLowestSectionsIso_hom,h₀,R.map_comp]
  simp only [Category.assoc]
  change s.inv.app ((J Y).obj (A Y)) ≫ HV.map (QV.map eY) ≫ HV.map wY ≫
    HV.map (ψ ≫ R.map (inv t) ≫ R.map (QX.map v)) =
    m f L₀ adj₀ ≫ s.inv.app ((J X).obj (A X)) ≫ HV.map (QV.map eX) ≫ HV.map wX
  rw [← HV.map_comp_assoc,← HV.map_comp,← HV.map_comp]
  simp only [Category.assoc]
  change s.inv.app ((J Y).obj (A Y)) ≫ HV.map (QV.map eY ≫ wY ≫ ψ ≫ R.map (inv t) ≫ R.map (QX.map v)) =
    m f L₀ adj₀ ≫ s.inv.app ((J X).obj (A X)) ≫ HV.map (QV.map eX ≫ wX)
  have h₃' : (eY ≫ b) ≫ (J X).mapCochainComplexPlus.map v = σ f L₀ adj₀ ≫ eX :=
    (Category.assoc _ _ _).trans h₃
  rw [reassoc_of% h₁,h₂,← QV.map_comp_assoc,← QV.map_comp_assoc,h₃',QV.map_comp]
  simp only [HV.map_comp,Category.assoc,reassoc_of% h₄]

/-- Evaluate the actual full derived pullback of a constant-sheaf class
on the global unit. This uses the given cochain map on coefficients. -/
theorem evaluatePullbackClass
    {K : CochainComplex.Plus (S Y)} {L : CochainComplex.Plus (S X)} {n : ℤ}
    (b : L₀.mapCochainComplexPlus.obj K ⟶ L)
    (α : DisjointDerivedHom.complexHypercohomology Y K.obj n) :
    constantGlobalUnit Y ≫ derivedConstantSectionClass (J Y) K n α ≫
      (DerivedCategory.Plus.homologyFunctor V n).map ((derivedSectionsPullback f L₀ adj₀).app (DerivedCategory.Plus.Q.obj K) ≫
        (J X).rightDerivedFunctorPlus.map (plusCochainComparison L₀ b)) =
      constantGlobalUnit X ≫ derivedConstantSectionClass (J X) L n
        (transport L₀.mapDerivedCategory (exactFullSingleIso L₀ (k f L₀ adj₀))
          (fullCochainComparison L₀ b) α) := by
  let : NatTrans.CommShift (derivedSectionsPullback f L₀ adj₀) ℤ := derivedSectionsPullback_commShift f L₀ adj₀
  let β := transport L₀.mapDerivedCategory (exactFullSingleIso L₀ (k f L₀ adj₀))
    (fullCochainComparison L₀ b) α
  have hc : plusClass L n β = ((exactPlusSingleIso L₀ (k f L₀ adj₀)).inv ≫
      (plusClass K n α).map L₀.rightDerivedFunctorPlus) ≫ (plusCochainComparison L₀ b)⟦n⟧' := by
    simpa only [transport,Category.assoc,β] using plusClass_transport_cochain L₀ (k f L₀ adj₀) b α
  have h := derivedConstantSectionClass_of_pullback (J Y) (J X) L₀.rightDerivedFunctorPlus
    (derivedSectionsPullback f L₀ adj₀) n (exactPlusSingleIso L₀ (k f L₀ adj₀)) (plusCochainComparison L₀ b)
    α β (m f L₀ adj₀) (degreeZeroComparison f L₀ adj₀) hc
  calc
    _ = constantGlobalUnit Y ≫ m f L₀ adj₀ ≫ derivedConstantSectionClass (J X) L n β :=
      congrArg (constantGlobalUnit Y ≫ ·) h
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ derivedConstantSectionClass (J X) L n β) (constantSectionsPullback_unit f L₀ adj₀))

#print axioms evaluatePullbackClass

end
end MumfordUpstream.ComplexConstantSectionPullback
