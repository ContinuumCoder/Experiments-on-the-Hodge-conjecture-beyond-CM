import MumfordUpstream.CubicIntrinsicShiftedImageDeck
import MumfordUpstream.CubicDeligneRestrictionNormalization
import MumfordUpstream.RationalClosedShiftComparisons
import MumfordUpstream.DerivedGlobalScalarShift

/-! The two actual global intersection-cohomology realizations use the
same scalar and normal-degree comparisons. -/

namespace MumfordUpstream.CubicOrientedSourceShiftComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.CurveDerivedPushforward
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicDeligneAdditiveOrientation MumfordUpstream.CubicIntrinsicImageDeck
open MumfordUpstream.CubicIntrinsicShiftedImageDeck MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.RationalClosedShiftComparisons MumfordUpstream.RationalDerivedGlobalRectangle
open MumfordUpstream.DerivedGlobalScalarShift MumfordUpstream.AmbientBettiComparison
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.DerivedExactCohomologyFunctor
open MumfordUpstream.RationalDerivedGlobalScalarDeck
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.{0} ℚ
private abbrev UQ : Q ⥤ Ab := forget₂ _ _
private abbrev A := ambientTop
private abbrev Z := compactWitnessTop
private abbrev f : Z ⟶ A := TopCat.ofHom ⟨witnessInclusion,witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev K := compactWitnessDeligneComplex
private abbrev F (X : TopCat.{0}) := rationalSheafForget X
private abbrev J (X : TopCat.{0}) := rationalGlobalSections X
private abbrev G (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (g : X ⟶ Y) := rationalSheafPushforward g

local instance (priority := 2000) standardDerivedShift {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] :
    F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F
local instance derivedQ : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance derivedAb : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance derivedRSh (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance derivedASh (X : TopCat.{0}) : HasDerivedCategory (TopCat.Sheaf Ab X) := HasDerivedCategory.standard _
local instance forgetAdditive (X : TopCat.{0}) : (F X).Additive := rationalSheafForgetAdditive X
local instance additiveSections (X : TopCat.{0}) : (G X).Additive := ⟨by intros; rfl⟩
local instance rationalSections (X : TopCat.{0}) : (J X).Additive := by
  let T := (sheafSections (Opens.grothendieckTopology X) Q).obj (Opposite.op (⊤ : Opens X))
  let : T.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm
local instance pushforwardAdditive {X Y : TopCat.{0}} (g : X ⟶ Y) : (P g).Additive := ⟨by intros; apply Sheaf.hom_ext; rfl⟩

private abbrev R (X : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves X)
private abbrev Hq := DerivedCategory.Plus.homologyFunctor Q
private abbrev Ha := DerivedCategory.Plus.homologyFunctor Ab
private abbrev Fd (X : TopCat.{0}) := (F X).rightDerivedFunctorPlus
private abbrev Jd (X : TopCat.{0}) := derivedRationalGlobalSections X
private abbrev Gd (X : TopCat.{0}) := (G X).rightDerivedFunctorPlus
private abbrev Pd {X Y : TopCat.{0}} (g : X ⟶ Y) := derivedRationalPushforward g
private abbrev r := (Pd f).obj K
private abbrev s := (Pd f).obj (K⟦(-2 : ℤ)⟧)
private abbrev η (X : TopCat.{0}) := (forgetDerivedGammaIso X).symm

local instance ratPushShift {X Y : TopCat.{0}} (g : X ⟶ Y) : (Pd g).CommShift ℤ :=
  standardRightDerivedCommShift (P g)
local instance ratGlobalShift (X : TopCat.{0}) : (Jd X).CommShift ℤ := standardRightDerivedCommShift (J X)
local instance ratPushGlobalShift {X Y : TopCat.{0}} (g : X ⟶ Y) : (Pd g ⋙ Jd Y).CommShift ℤ := by
  change ((P g).rightDerivedFunctorPlus ⋙ (J Y).rightDerivedFunctorPlus).CommShift ℤ
  infer_instance
local instance ratGlobalForgetShift (X : TopCat.{0}) :
    (derivedRationalGlobalSections X ⋙ (forget₂ Q Ab).rightDerivedFunctorPlus).CommShift ℤ := by
  letI : ((forget₂ Q Ab).rightDerivedFunctorPlus).CommShift ℤ := standardRightDerivedCommShift (forget₂ Q Ab)
  infer_instance

/-- Forgetting rational scalars on the global cohomology of the support. -/
def orientedSupportScalarIso (X : TopCat.{0}) (n : ℤ) (L : R X) :=
  scalarGlobalCohomologyIso (F X) (J X) (G X) UQ (η X) n L

private abbrev scalar := orientedSupportScalarIso

private theorem scalarNormalizations_eq (X : TopCat.{0}) :
    rationalDerivedGlobalScalarIso X = forgetDerivedGammaIso X := by
  rfl

private abbrev sq := ((Hq 0).shiftIso (-2 : ℤ) 6 4 (by decide)).hom
private abbrev sa := ((Ha 0).shiftIso (-2 : ℤ) 6 4 (by decide)).hom

private theorem rationalClosedShift_hom {X Y : TopCat.{0}} (g : X ⟶ Y) (L : R X) :
    (Hq 6).map ((Jd Y).map (((Pd g).commShiftIso (-2 : ℤ)).hom.app L)) ≫
      (Hq 6).map (((Jd Y).commShiftIso (-2 : ℤ)).hom.app ((Pd g).obj L)) ≫
      sq.app ((Jd Y).obj ((Pd g).obj L)) ≫ (hypercohomology_pushforwardIso g 4 L).hom =
    (rationalClosedShiftGlobalIso g L).hom := by
  let S := shiftFunctor (DerivedCategory.Plus Q) (-2 : ℤ)
  let a := ((Pd g).commShiftIso (-2 : ℤ)).hom.app L
  let c := ((Jd Y).commShiftIso (-2 : ℤ)).hom.app ((Pd g).obj L)
  let d := ((Jd X).commShiftIso (-2 : ℤ)).hom.app L
  let θ := (rationalDerivedSectionsImageIso g).hom
  let : NatTrans.CommShift θ ℤ := rationalDerivedSectionsImageIso_commShift g
  have hθ : (Jd Y).map a ≫ c ≫ S.map (θ.app L) = θ.app (L⟦(-2 : ℤ)⟧) ≫ d := by
    simpa only [a,c,d,S,Functor.commShiftIso_comp_hom_app,Category.assoc] using
      NatTrans.shift_app_comm θ (-2 : ℤ) L
  have hs : (Hq 6).map (S.map (θ.app L)) ≫ sq.app ((Jd X).obj L) =
    sq.app ((Jd Y).obj ((Pd g).obj L)) ≫ (Hq 4).map (θ.app L) := sq.naturality (θ.app L)
  unfold rationalClosedShiftGlobalIso hypercohomology_pushforwardIso
  rw [← rationalDerivedSectionsImageIso_eq_sections]
  change (Hq 6).map ((Jd Y).map a) ≫ (Hq 6).map c ≫ sq.app ((Jd Y).obj ((Pd g).obj L)) ≫
    (Hq 4).map (θ.app L) = (Hq 6).map (θ.app (L⟦(-2 : ℤ)⟧)) ≫ (Hq 6).map d ≫ sq.app ((Jd X).obj L)
  have hθ' : ((Jd Y).map a ≫ c) ≫ S.map (θ.app L) = θ.app (L⟦(-2 : ℤ)⟧) ≫ d :=
    (Category.assoc _ _ _).trans hθ
  rw [← hs,← (Hq 6).map_comp_assoc,← (Hq 6).map_comp_assoc,hθ',(Hq 6).map_comp_assoc]

/-- The shifted closed additive image is the change of coefficients of
the actual rational direct image of the shifted Deligne object. -/
def compactOrientedClosedShiftIso : (Fd A).obj s ≅ compactShiftedAdditiveImage :=
  (Fd A).mapIso (((Pd f).commShiftIso (-2 : ℤ)).app K) ≪≫ (((Fd A).commShiftIso (-2 : ℤ)).app r)

/-- The oriented support comparison and the shifted additive one give the
same intrinsic degree-four class. -/
theorem compactOrientedClosedShiftIH4Iso :
    (Ha 6).mapIso ((Gd A).mapIso compactOrientedClosedShiftIso) ≪≫ compactShiftedAdditiveImageH6Iso =
      scalar A 6 s ≪≫ UQ.mapIso (rationalClosedShiftGlobalIso f K) := by
  apply Iso.ext
  let q := ((Pd f).commShiftIso (-2 : ℤ)).hom.app K
  let h := ((Fd A).commShiftIso (-2 : ℤ)).hom.app r
  let g := ((Gd A).commShiftIso (-2 : ℤ)).hom.app ((Fd A).obj r)
  let v := UQ.mapIso compactClosedImageIH4Iso
  let : HasDerivedCategory (RationalSheaves A) := derivedRSh A
  let : HasDerivedCategory (TopCat.Sheaf Ab A) := derivedASh A
  let : (F A).Additive := forgetAdditive A
  let : (J A).Additive := rationalSections A
  let : (G A).Additive := additiveSections A
  let : (Jd A).CommShift ℤ := ratGlobalShift A
  let : ((forget₂ Q Ab).rightDerivedFunctorPlus).CommShift ℤ := standardRightDerivedCommShift (forget₂ Q Ab)
  let : (Jd A ⋙ UQ.rightDerivedFunctorPlus).CommShift ℤ := ratGlobalForgetShift A
  let : NatTrans.CommShift (η A).symm.hom ℤ := forgetDerivedGammaIso_commShift A
  let : NatTrans.CommShift (η A).hom ℤ := NatTrans.CommShift.of_iso_inv (η A).symm ℤ
  have hScalar := scalarGlobalCohomologyIso_shiftTwo (F A) (J A) (G A) UQ (η A) 6 4 (by decide) r
  have hNat := scalarGlobalCohomologyIso_naturality (F A) (J A) (G A) UQ (η A) 6 q
  have hRat := rationalClosedShift_hom f K
  change (Ha 6).map ((Gd A).map h) ≫ (Ha 6).map g ≫ sa.app ((Gd A).obj ((Fd A).obj r)) ≫
    (scalar A 4 r).hom = (scalar A 6 (r⟦(-2 : ℤ)⟧)).hom ≫
      UQ.map ((Hq 6).map (((Jd A).commShiftIso (-2 : ℤ)).hom.app r) ≫ sq.app ((Jd A).obj r)) at hScalar
  change (Ha 6).map ((Gd A).map ((Fd A).map q)) ≫ (scalar A 6 (r⟦(-2 : ℤ)⟧)).hom =
    (scalar A 6 s).hom ≫ UQ.map ((Hq 6).map ((Jd A).map q)) at hNat
  change (Hq 6).map ((Jd A).map q) ≫
    (Hq 6).map (((Jd A).commShiftIso (-2 : ℤ)).hom.app r) ≫ sq.app ((Jd A).obj r) ≫
    (hypercohomology_pushforwardIso f 4 K).hom = (rationalClosedShiftGlobalIso f K).hom at hRat
  change (Ha 6).map ((Gd A).map ((Fd A).map q ≫ h)) ≫
      ((Ha 6).map g ≫ sa.app ((Gd A).obj ((Fd A).obj r))) ≫ (scalar A 4 r).hom ≫ v.hom =
    (scalar A 6 s).hom ≫ UQ.map (rationalClosedShiftGlobalIso f K).hom
  simp only [Functor.map_comp,Category.assoc]
  rw [reassoc_of% hScalar,reassoc_of% hNat]
  change (scalar A 6 s).hom ≫ UQ.map ((Hq 6).map ((Jd A).map q)) ≫
      UQ.map ((Hq 6).map (((Jd A).commShiftIso (-2 : ℤ)).hom.app r) ≫ sq.app ((Jd A).obj r)) ≫
      UQ.map (hypercohomology_pushforwardIso f 4 K).hom = _
  rw [← UQ.map_comp_assoc,← UQ.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun u => (scalar A 6 s).hom ≫ UQ.map u) hRat

#print axioms compactOrientedClosedShiftIH4Iso

end
end MumfordUpstream.CubicOrientedSourceShiftComparison
