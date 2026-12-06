import MumfordUpstream.AdditiveDerivedConstantComposition
import MumfordUpstream.PositiveDerivedImageNaturality
import MumfordUpstream.ComplexCochainScalar
import MumfordUpstream.ComplexSingularAugmentationOpen

/-! Complex scalars commute with restriction of standard additive
constants before and after passing to the derived category. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev Cst (X : TopCat.{0}) := constantSheaf (J X) Ab
private abbrev Cpr (X : TopCat.{0}) : Ab ⥤ (Opens X)ᵒᵖ ⥤ Ab := Functor.const (Opens X)ᵒᵖ
private abbrev g (a : ℂ) := UC.map (a • (𝟙 C))
private abbrev L (X : TopCat.{0}) := (CochainComplex.single₀ (A X)).obj (complexSupportConstant X)
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := complexSupportPushforward f

local instance constantScalarDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance constantScalarPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  complexSupportPushforward_additive f

private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
private abbrev P₀ {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).mapHomologicalComplex (.up ℕ)

/-- Scalar multiplication on the additive constant sheaf. -/
def complexConstantSheafScalar (X : TopCat.{0}) (a : ℂ) :
    complexSupportConstant X ⟶ complexSupportConstant X :=
  (Cst X).map (g a)

theorem constantRestriction_natural_map {X Y : TopCat.{0}} (f : X ⟶ Y) {B D : Ab} (a : B ⟶ D) :
    (Cst Y).map a ≫ constantRestriction f D =
      constantRestriction f B ≫ (P f).map ((Cst X).map a) := by
  let p := TopCat.Presheaf.pushforward Ab f
  let t (K : Ab) := toSheafify (J Y) ((Cpr Y).obj K)
  let u (K : Ab) := toSheafify (J X) ((Cpr X).obj K)
  let kr (K : Ab) := (constantRestriction f K).hom
  let d (Z : TopCat.{0}) := ((Cst Z).map a).hom
  have ha : t B ≫ d Y = (Cpr Y).map a ≫ t D :=
    (toSheafify_naturality (J Y) ((Cpr Y).map a)).symm
  have hb : u B ≫ d X = (Cpr X).map a ≫ u D :=
    (toSheafify_naturality (J X) ((Cpr X).map a)).symm
  have hk (K : Ab) : t K ≫ kr K = p.map (u K) :=
    toSheafify_constantRestriction f K
  apply CategoryTheory.Sheaf.hom_ext
  apply sheafify_hom_ext
  · exact ((P f).obj ((Cst X).obj D)).property
  change t B ≫ d Y ≫ kr D = t B ≫ kr B ≫ p.map (d X)
  rw [← Category.assoc (t B),ha,Category.assoc,hk D, ← Category.assoc (t B),hk B,
    ← p.map_comp,hb,p.map_comp]
  rfl

/-- Multiplication by a complex scalar on the standard coefficients,
realized first on the nonnegative complex of additive sheaves. -/
def complexStandardConstantScalar (X : TopCat.{0}) (a : ℂ) : L X ⟶ L X :=
  (CochainComplex.single₀ (A X)).map (complexConstantSheafScalar X a)

private abbrev Z₀ (X : TopCat.{0}) := (Q X).obj (positiveComplex (L X))

def complexStandardConstantDerivedScalar (X : TopCat.{0}) (a : ℂ) : Z₀ X ⟶ Z₀ X :=
  (Q X).map (positiveComplexMap (complexStandardConstantScalar X a))

theorem complexStandardConstantScalar_restrict {X Y : TopCat.{0}} (f : X ⟶ Y) (a : ℂ) :
    complexStandardConstantScalar Y a ≫ complexConstantRestrictionNat f =
      complexConstantRestrictionNat f ≫ (P₀ f).map (complexStandardConstantScalar X a) := by
  let s := (CochainComplex.single₀ (A Y))
  let q := (singleMapHomologicalComplex (P f) (.up ℕ) 0).inv
  let aX := (Cst X).map (g a)
  let aY := (Cst Y).map (g a)
  let c := constantRestriction f (AddCommGrpCat.of ℂ)
  have hn := q.naturality aX
  change s.map ((P f).map aX) ≫ q.app (complexSupportConstant X) =
    q.app (complexSupportConstant X) ≫ (P₀ f).map (complexStandardConstantScalar X a) at hn
  have hc : aY ≫ c = c ≫ (P f).map aX := constantRestriction_natural_map f (g a)
  change s.map aY ≫ (s.map c ≫ q.app (complexSupportConstant X)) =
    (s.map c ≫ q.app (complexSupportConstant X)) ≫ (P₀ f).map (complexStandardConstantScalar X a)
  rw [← Category.assoc,← s.map_comp,hc,s.map_comp,Category.assoc,hn,Category.assoc]

theorem complexStandardConstantDerivedScalar_restrict {X Y : TopCat.{0}} (f : X ⟶ Y) (a : ℂ) :
    complexStandardConstantDerivedScalar Y a ≫ derivedComplexConstantRestriction f =
      derivedComplexConstantRestriction f ≫ (R f).map (complexStandardConstantDerivedScalar X a) := by
  rw [derivedComplexConstantRestriction_readout,complexStandardConstantDerivedScalar,
    positiveCochainToRightDerivedPushforward_precomp,complexStandardConstantScalar_restrict,
    ← positiveCochainToRightDerivedPushforward_postcomp]
  rfl

#print axioms complexStandardConstantDerivedScalar_restrict

end
end MumfordUpstream.ComplexSupportInjective
