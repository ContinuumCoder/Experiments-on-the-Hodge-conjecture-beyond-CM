import MumfordUpstream.OrdinaryLocalizationGlobalReadout
import MumfordUpstream.ComplexLocalizationPurity
import MumfordUpstream.SingleNormalShiftCohomology

/-! Moving the unshifted support orientation to the third member of
the ordinary localization triangle preserves its global readout. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory TopologicalSpace
open MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.SingleNormalShiftCohomology
open Mumford.SingleDegreeNormalization
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance ordinaryOrientationShiftSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance ordinaryOrientationShiftGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance ordinaryOrientationShiftGlobalAdditive (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

private abbrev R (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev G (X : TopCat.{0}) (n : ℤ) := R X ⋙ H n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev S (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.singleFunctor (A X) n
private abbrev f (X : TopCat.{0}) := shiftFunctor (DerivedCategory.Plus (A X)) (1 : ℤ)
private abbrev K (X : TopCat.{0}) (V : Opens X) := (Q X).obj (relativeSupportComplex X V)

local instance ordinaryOrientationShiftDerivedCommShift (X : TopCat.{0}) : (R X).CommShift ℤ := standardRightDerivedCommShift (Γ X)

private abbrev s {X : TopCat.{0}} (L : A X) :=
  (((DerivedCategory.Plus.singleFunctors (A X)).shiftIso (1 : ℤ) 1 2 (by decide)).app L)

/-- The orientation in the ordinary localization cone induced by a
normal orientation in the unshifted support complex. -/
def ordinaryLocalizationOrientationOfUnshifted {X : TopCat.{0}} (V : Opens X) (L : A X)
    (b : (S X 2).obj L ≅ K X V) :
    (S X 1).obj L ≅ (ordinaryLocalizationTriangle X V).obj₃ :=
  (s L).symm ≪≫ (f X).mapIso b

private def shiftGlobal {X : TopCat.{0}} (n : ℤ) :
    f X ⋙ G X n ≅ G X (1+n) := by
  let u := (R X).commShiftIso (1 : ℤ)
  let v := (H 0).shiftIso (1 : ℤ) n (1+n) rfl
  refine NatIso.ofComponents (fun M => (H n).mapIso (u.app M) ≪≫ v.app ((R X).obj M)) ?_
  intro M N a
  have hu := u.hom.naturality a
  have hv := v.hom.naturality ((R X).map a)
  change (H n).map ((R X).map ((f X).map a)) ≫
      ((H n).map (u.hom.app N) ≫ v.hom.app ((R X).obj N)) =
    ((H n).map (u.hom.app M) ≫ v.hom.app ((R X).obj M)) ≫ (H (1+n)).map ((R X).map a)
  erw [← (H n).map_comp_assoc,hu,(H n).map_comp_assoc,hv]
  exact (Category.assoc _ _ _).symm

/-- Standard readout of a closed coefficient placed in degree one
against the same coefficient placed in degree two. -/
def ordinaryLocalizationClosedLineShift {X : TopCat.{0}} (L : A X) (n : ℤ) :
    (G X n).obj ((S X 1).obj L) ≅ (G X (1+n)).obj ((S X 2).obj L) :=
  (G X n).mapIso (s L).symm ≪≫ (shiftGlobal n).app ((S X 2).obj L)

theorem ordinaryLocalizationClosedLineShift_natural {X : TopCat.{0}} {L M : A X}
    (a : L ⟶ M) (n : ℤ) :
    (G X n).map ((S X 1).map a) ≫ (ordinaryLocalizationClosedLineShift M n).hom =
      (ordinaryLocalizationClosedLineShift L n).hom ≫ (G X (1+n)).map ((S X 2).map a) := by
  let f := G X n
  let p := shiftGlobal (X := X) n
  let j := ((DerivedCategory.Plus.singleFunctors (A X)).shiftIso (1 : ℤ) 1 2 (by decide)).inv
  have hj : (S X 1).map a ≫ (s M).inv = (s L).inv ≫ (shiftFunctor _ (1 : ℤ)).map ((S X 2).map a) :=
    j.naturality a
  have hp : f.map ((shiftFunctor _ (1 : ℤ)).map ((S X 2).map a)) ≫ p.hom.app ((S X 2).obj M) =
    p.hom.app ((S X 2).obj L) ≫ (G X (1+n)).map ((S X 2).map a) := p.hom.naturality _
  change f.map ((S X 1).map a) ≫ f.map (s M).inv ≫ p.hom.app ((S X 2).obj M) =
    (f.map (s L).inv ≫ p.hom.app ((S X 2).obj L)) ≫ (G X (1+n)).map ((S X 2).map a)
  rw [← f.map_comp_assoc,hj,f.map_comp_assoc,hp,Category.assoc]

#print axioms ordinaryLocalizationClosedLineShift_natural

/-- The same unshifted support morphism is used in global cohomology
whether the degree shift is removed before or after orientation. -/
theorem ordinaryLocalizationOrientationOfUnshifted_global {X : TopCat.{0}}
    (V : Opens X) (L : A X) (b : (S X 2).obj L ≅ K X V) (n : ℤ) :
    (G X n).map (ordinaryLocalizationOrientationOfUnshifted V L b).hom ≫
      (ordinaryLocalizationGlobalShiftIso X V n).hom =
    (ordinaryLocalizationClosedLineShift L n).hom ≫ (G X (1+n)).map b.hom := by
  let h := G X n
  let h' := G X (1+n)
  let p := shiftGlobal (X := X) n
  have hV : (ordinaryLocalizationGlobalShiftIso X V n).hom = p.hom.app (K X V) := rfl
  have hN : h.map ((f X).map b.hom) ≫ p.hom.app (K X V) =
      p.hom.app ((S X 2).obj L) ≫ h'.map b.hom :=
    p.hom.naturality b.hom
  change h.map ((s L).inv ≫ (f X).map b.hom) ≫ (ordinaryLocalizationGlobalShiftIso X V n).hom =
    (h.map (s L).inv ≫ p.hom.app ((S X 2).obj L)) ≫ h'.map b.hom
  erw [h.map_comp,hV,Category.assoc,hN]
  exact (Category.assoc _ _ _).symm

#print axioms ordinaryLocalizationOrientationOfUnshifted_global

/-- The unshifted normal cohomology readout agrees with the surviving
degree-one readout on the ordinary localization cone. -/
theorem ordinaryLocalizationOrientationOfUnshifted_homology {X : TopCat.{0}}
    (V : Opens X) (L : A X) (b : (S X 2).obj L ≅ K X V) :
    (singleCohomologyIso (A X) 1).inv.app L ≫
      (DerivedCategory.Plus.homologyFunctor (A X) 1).map
        (ordinaryLocalizationOrientationOfUnshifted V L b).hom ≫
      (MumfordUpstream.ComplexLocalizationPurity.ordinaryLocalizationDegreeOneIso X V).hom =
    (singleCohomologyIso (A X) 2).inv.app L ≫
      (DerivedCategory.Plus.homologyFunctor (A X) 2).map b.hom ≫
      (DerivedCategory.homologyFunctorFactors (A X) 2).hom.app (relativeSupportComplex X V).obj := by
  let P := DerivedCategory.Plus.homologyFunctor (A X)
  let e := (singleCohomologyIso (A X) 1).app L
  let a := (singleCohomologyIso (A X) 2).app L
  let p := (P 0).shiftIso (1 : ℤ) 1 2 (by decide)
  let F := (DerivedCategory.homologyFunctorFactors (A X) 2).hom.app (relativeSupportComplex X V).obj
  have h : (P 1).map (s L).inv ≫ p.hom.app ((S X 2).obj L) ≫ a.hom = e.hom :=
    (Category.assoc _ _ _).symm.trans (derivedSingleNormalShift_homology L)
  have h₀ : e.inv ≫ (P 1).map (s L).inv ≫ p.hom.app ((S X 2).obj L) = a.inv := by
    apply (cancel_mono a.hom).mp
    simp only [Category.assoc,h,e.inv_hom_id,a.inv_hom_id]
  have h₁ : (P 1).map ((f X).map b.hom) ≫ p.hom.app (K X V) =
      p.hom.app ((S X 2).obj L) ≫ (P 2).map b.hom := p.hom.naturality _
  change e.inv ≫ (P 1).map ((s L).inv ≫ (f X).map b.hom) ≫ (p.hom.app (K X V) ≫ F) = _
  simp only [Functor.map_comp,Category.assoc]
  erw [reassoc_of% h₁,reassoc_of% h₀]
  rfl

#print axioms ordinaryLocalizationOrientationOfUnshifted_homology

end
end MumfordUpstream.ComplexSupportInjective
