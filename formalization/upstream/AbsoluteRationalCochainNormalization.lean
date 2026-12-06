import MumfordUpstream.AbsoluteLocallyConstantModel
import MumfordUpstream.OrdinarySectionsCoefficientReadout
import MumfordUpstream.RationalResolutionDerivedGlobal

/-! The rational module and additive readouts agree on the original
global injective cochain resolution. -/

namespace MumfordUpstream.AbsoluteRationalCochainNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.RationalOpenCochainComparison MumfordUpstream.AbsoluteLocallyConstantModel
open MumfordUpstream.RationalResolutionDerivedGlobal MumfordUpstream.CurveBettiGlobalComparison
open MumfordUpstream.GlobalCochainCoefficientSquare MumfordUpstream.OrdinarySectionsCoefficientReadout
open MumfordUpstream.MapExtendHomologyCompatibility
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.{0} ℚ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev V : Q ⥤ Ab := forget₂ _ _
private abbrev U := Mumford.RationalCoefficientSheaves.rationalSheafForget
private abbrev G := rationalGlobalSections
private abbrev T (X : TopCat.{0}) := rationalSheafSections (⊤ : Opens X)
private abbrev N := ComplexShape.up ℕ
private abbrev Z := ComplexShape.up ℤ
private abbrev e := ComplexShape.embeddingUpNat

local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (T X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (U X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (G X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Q).right_adjoint_additive

variable {X : TopCat.{0}} (I : InjectiveResolution (constantRationalSheaf X))

private abbrev J := injectiveResolutionPlus I
private abbrev L := ((G X).mapHomologicalComplex Z).obj (J I).obj
private abbrev W := ((T X).mapHomologicalComplex N).obj I.cocomplex
private abbrev W₀ := (V.mapHomologicalComplex N).obj (W I)
private abbrev I₀ := ((U X).mapHomologicalComplex N).obj I.cocomplex
private abbrev i := mapExtendCanonicalIso (U X) I.cocomplex e
private abbrev q := mapExtendCanonicalIso (Γ X) (I₀ I) e
private abbrev p := mapCochainComplexPlusCompNatIso (G X) V (rationalCoefficientsGlobalIso X)
private abbrev r := (p (X := X)).hom.app (J I)
private abbrev m := (r I).hom ≫ ((Γ X).mapHomologicalComplex Z).map (i I).hom
private abbrev σ := rationalGlobalSections_topIso X
private abbrev t := (NatIso.mapHomologicalComplex σ Z).hom.app (J I).obj

private theorem forgetCochain_eq :
    (r I).hom = (V.mapHomologicalComplex Z).map (t I) := by
  apply HomologicalComplex.Hom.ext
  funext z
  rw [mapCochainComplexPlusCompNatIso_hom_f]
  change V.map (σ.hom.app ((J I).obj.X z)) ≫ 𝟙 _ = V.map (σ.hom.app ((J I).obj.X z))
  exact Category.comp_id _

private theorem forgetCochain_extend :
    m I ≫ (q I).hom = (V.mapHomologicalComplex Z).map (sectionsExtendIso I.cocomplex).hom.hom ≫
      (mapExtendCanonicalIso V (W I) e).hom := by
  let E₁ := (mapExtendCanonicalIso (T X) I.cocomplex e).hom
  let E₂ := (mapExtendCanonicalIso V (W I) e).hom
  have h₁ : ((Γ X).mapHomologicalComplex Z).map (i I).hom ≫ (q I).hom =
      (mapExtendCanonicalIso (U X ⋙ Γ X) I.cocomplex e).hom :=
    mapExtendCanonicalIso_composition (U X) I.cocomplex e (Γ X)
  have h₂ : (V.mapHomologicalComplex Z).map E₁ ≫ E₂ =
      (mapExtendCanonicalIso (T X ⋙ V) I.cocomplex e).hom :=
    mapExtendCanonicalIso_composition (T X) I.cocomplex e V
  have h₃ : (sectionsExtendIso I.cocomplex).hom.hom = t I ≫ E₁ := sectionsExtendIso_map_hom I.cocomplex
  change ((r I).hom ≫ ((Γ X).mapHomologicalComplex Z).map (i I).hom) ≫ (q I).hom =
    (V.mapHomologicalComplex Z).map (sectionsExtendIso I.cocomplex).hom.hom ≫ E₂
  rw [Category.assoc,h₁,forgetCochain_eq,h₃, (V.mapHomologicalComplex Z).map_comp, Category.assoc]
  exact congrArg (((V.mapHomologicalComplex Z).map (t I)) ≫ ·) h₂.symm

theorem rationalInjectiveCochainCoefficient_readout (n : ℕ) :
    V.map (((W I).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫
      homologyMap (sectionsExtendIso I.cocomplex).inv.hom (n : ℤ)) ≫
        (((L I).sc (n : ℤ)).mapHomologyIso V).inv ≫ homologyMap (r I).hom (n : ℤ) ≫
        homologyMap (((Γ X).mapHomologicalComplex Z).map (i I).hom) (n : ℤ) =
      (((W I).sc n).mapHomologyIso V).inv ≫
        ((W₀ I).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).inv ≫ homologyMap (q I).inv (n : ℤ) := by
  let t : L I ≅ (W I).extend e := (CochainComplex.Plus.ι Q).mapIso (sectionsExtendIso I.cocomplex)
  have hi : t.inv = (sectionsExtendIso I.cocomplex).inv.hom := rfl
  have h : m I ≫ (q I).hom = (V.mapHomologicalComplex Z).map t.hom ≫
      (mapExtendCanonicalIso V (W I) e).hom := forgetCochain_extend I
  simpa only [m,hi,homologyMap_comp,Category.assoc] using
    ordinarySectionsCoefficientReadout V t (q I) (m I) h n

#print axioms rationalInjectiveCochainCoefficient_readout

end
end MumfordUpstream.AbsoluteRationalCochainNormalization
