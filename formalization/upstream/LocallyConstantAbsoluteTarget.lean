import MumfordUpstream.LocallyConstantBettiCoefficient
import MumfordUpstream.FieldConstantSheafOrientation
import MumfordUpstream.ConstantModuleAcyclic
import MumfordUpstream.IntegerResolutionAugmentation
import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution

/-! The absolute additive target for the ordinary locally constant
coefficient readout, with the standard global-sections convention. -/

namespace MumfordUpstream.LocallyConstantAbsoluteTarget

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.ConstantModuleAcyclic
open MumfordUpstream MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.LocallyConstantModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev E := ComplexShape.embeddingUpNat

local instance absoluteTargetAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance absoluteTargetSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance absoluteTargetΓ₀Add (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance absoluteTargetΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev S (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A X) 0
private abbrev Γ₀d (X : TopCat.{0}) := (Γ₀ X).rightDerivedFunctorPlus
private abbrev Γd (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev one {X : TopCat.{0}} (L : A X) : CochainComplex.Plus (A X) :=
  ⟨(CochainComplex.singleFunctor (A X) 0).obj L, ⟨0,inferInstance⟩⟩
private abbrev extendedOne {X : TopCat.{0}} (L : A X) : CochainComplex.Plus (A X) :=
  ⟨((CochainComplex.single₀ (A X)).obj L).extend E,⟨0,inferInstance⟩⟩

/-- The degree-zero object on the nonnegative singular complex is the
same additive coefficient used by the absolute derived readout. -/
def extendedOneIso {X : TopCat.{0}} (L : A X) : extendedOne L ≅ one L :=
  (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso (extendSingleIso E L 0 0 rfl)

private def globalTopIso (X : TopCat.{0}) : Γ₀d X ≅ Γd X :=
  rightDerivedNatIso (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) Ab
    (isTerminalTop : IsTerminal (⊤ : Opens X)))

/-- The additive cohomology target after removing the closed normal shift. -/
def additiveAbsoluteTargetIso {X : TopCat.{0}} {L M : A X} (i : L ≅ M) (n : ℤ) :
    (H n).obj ((Γ₀d X).obj ((S X).obj L)) ≅
      (H n).obj ((Γd X).obj ((Q X).obj (extendedOne M))) :=
  (H n).mapIso ((Γ₀d X).mapIso ((S X).mapIso i ≪≫ (Q X).mapIso (extendedOneIso M).symm) ≪≫
    (globalTopIso X).app _)

def rationalAbsoluteTargetIso (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] (n : ℤ) :
    (H n).obj ((Γ₀d X).obj ((S X).obj
      ((rationalSheafForget X).obj (constantRationalSheaf X)))) ≅
      (H n).obj ((Γd X).obj ((Q X).obj (rationalLocallyConstantComplex X))) :=
  additiveAbsoluteTargetIso
    ((rationalSheafForget X).mapIso (constantModuleIso X (ModuleCat.of ℚ ℚ))) n

def complexAbsoluteTargetIso (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] (n : ℤ) :
    (H n).obj ((Γ₀d X).obj ((S X).obj
      ((sheafForget X).obj (fieldConstantSheaf ℂ X)))) ≅
      (H n).obj ((Γd X).obj ((Q X).obj (complexLocallyConstantComplex X))) :=
  additiveAbsoluteTargetIso
    ((sheafForget X).mapIso
      (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn X)) n

/-- Coefficient maps on the degree-zero sheaf act on the nonnegative
augmented model by extending its map in degree zero. -/
def extendedSingleMap {X : TopCat.{0}} {L M : A X} (f : L ⟶ M) :
    extendedOne L ⟶ extendedOne M :=
  ⟨extendMap ((CochainComplex.single₀ (A X)).map f) E⟩

theorem extendedOneIso_inv_natural {X : TopCat.{0}} {L M : A X} (f : L ⟶ M) :
    (show one L ⟶ one M from ⟨(CochainComplex.singleFunctor (A X) 0).map f⟩) ≫
      (extendedOneIso M).inv = (extendedOneIso L).inv ≫ extendedSingleMap f := by
  apply (CochainComplex.Plus.ι (A X)).map_injective
  exact IntegerResolutionAugmentation.extend_single_inv_natural f

theorem additiveAbsoluteTargetIso_natural {X : TopCat.{0}} {L M L' M' : A X}
    (i : L ≅ M) (j : L' ≅ M') (f : L ⟶ L') (g : M ⟶ M')
    (h : f ≫ j.hom = i.hom ≫ g) (n : ℤ) :
    (S X ⋙ Γ₀d X ⋙ H n).map f ≫ (additiveAbsoluteTargetIso j n).hom =
      (additiveAbsoluteTargetIso i n).hom ≫ (Γd X ⋙ H n).map ((Q X).map (extendedSingleMap g)) := by
  let a := Γ₀d X
  let b := Γd X
  let c := S X
  let q := Q X
  let d := H n
  let e := (globalTopIso X).hom
  have hu : c.map f ≫ c.map j.hom ≫ q.map (extendedOneIso M').inv =
      (c.map i.hom ≫ q.map (extendedOneIso M).inv) ≫ q.map (extendedSingleMap g) := by
    have hq := congrArg q.map (extendedOneIso_inv_natural g)
    have he : c.map g ≫ q.map (extendedOneIso M').inv =
        q.map (extendedOneIso M).inv ≫ q.map (extendedSingleMap g) := by
      rw [q.map_comp,q.map_comp] at hq
      exact hq
    have hc : c.map f ≫ c.map j.hom = c.map i.hom ≫ c.map g :=
      (c.map_comp f j.hom).symm.trans ((congrArg c.map h).trans (c.map_comp i.hom g))
    calc
      _ = (c.map f ≫ c.map j.hom) ≫ q.map (extendedOneIso M').inv := (Category.assoc _ _ _).symm
      _ = (c.map i.hom ≫ c.map g) ≫ q.map (extendedOneIso M').inv := congrArg (· ≫ _) hc
      _ = (c.map i.hom ≫ q.map (extendedOneIso M).inv) ≫ q.map (extendedSingleMap g) :=
        (Category.assoc _ _ _).trans ((congrArg (c.map i.hom ≫ ·) he).trans (Category.assoc _ _ _).symm)
  let p := c.map i.hom ≫ q.map (extendedOneIso M).inv
  let r := c.map j.hom ≫ q.map (extendedOneIso M').inv
  let v := q.map (extendedSingleMap g)
  have hm : a.map (c.map f) ≫ (a.map r ≫ e.app _) = (a.map p ≫ e.app _) ≫ b.map v := by
    calc
      _ = a.map (c.map f ≫ r) ≫ e.app _ := (a.map_comp_assoc _ _ _).symm
      _ = a.map (p ≫ v) ≫ e.app _ := congrArg (fun u => a.map u ≫ e.app _) hu
      _ = a.map p ≫ (a.map v ≫ e.app _) := a.map_comp_assoc _ _ _
      _ = _ := (congrArg (a.map p ≫ ·) (e.naturality v)).trans (Category.assoc _ _ _).symm
  exact (d.map_comp _ _).symm.trans ((congrArg d.map hm).trans (d.map_comp _ _))

#print axioms rationalAbsoluteTargetIso
#print axioms complexAbsoluteTargetIso
#print axioms additiveAbsoluteTargetIso_natural

end
end MumfordUpstream.LocallyConstantAbsoluteTarget
