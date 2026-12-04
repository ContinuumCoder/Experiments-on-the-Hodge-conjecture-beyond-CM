import MumfordUpstream.AdditiveGlobalDeck
import MumfordUpstream.InvariantOpenSupportQuasiIso
import MumfordUpstream.FlasqueSectionTruncation

/-! # The relative Betti comparison commutes with the derived support pullback -/

namespace MumfordUpstream.InvariantOpenDerivedSupportBetti

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.InvariantOpenRelativeBettiDeck MumfordUpstream.SupportedInjectiveCohomologyDeck
open MumfordUpstream.AdditiveGlobalDeck MumfordUpstream.CubicSupportBetti
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.RelativeOpenPullbackCast
open MumfordUpstream.SupportedSingularSheafDeck
open MumfordUpstream.FlasqueSectionTruncation
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
local instance aDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance abDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev DΓ (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev QX (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := ASh X)
private abbrev QA := DerivedCategory.Plus.Q (C := Ab)
private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)

variable (X : TopCat.{0}) (O : Opens X) (n : ℕ)
private abbrev K := (⟨supportedInjectiveComplex X O, ⟨0, inferInstance⟩⟩ : CochainComplex.Plus (ASh X))
private theorem supported_flasque (n : ℤ) : ((K X O).obj.X n).IsFlasque := by
  let I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
  let : (I.X n).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X _
  exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X O (I.X n)
private abbrev L := relativeSingularCohomology Q X (O : Set X) n
private abbrev Z := (HomologicalComplex.homologyFunctor C (.up ℕ) n).mapIso
  (relativeCochainPresheafTopIso Q X (O : Set X))

private def gammaUnitIso : QA.obj ((Γ X).mapCochainComplexPlus.obj (K X O)) ≅
    (DΓ X).obj ((QX X).obj (K X O)) :=
  @asIso _ _ _ _ ((Γ X).rightDerivedFunctorPlusUnit.app (K X O))
    (globalUnit_isIso_of_flasque (K X O) 0 (supported_flasque X O))

variable [T2Space X] [∀ V : Opens X, ParacompactSpace V] (hX : ContractibleNeighborhoodBasis X)

/-- The comparison from actual relative Betti cohomology to cohomology of
derived support, using the normalized supported injective resolution. -/
def relativeBettiDerivedSupportIso :
    UQ.obj (L X O n) ≅ (H n).obj ((DΓ X).obj ((QX X).obj (K X O))) :=
  UQ.mapIso (Z X O n).symm ≪≫ relativeBettiToInjectiveSectionsIso n hX O ≪≫
    ((DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).app
      ((Γ X).mapCochainComplexPlus.obj (K X O)).obj).symm ≪≫
    (H n).mapIso (gammaUnitIso X O)

/-- The normalized Betti comparison recovers the actual class in supported
singular then injective sections when evaluated in the chosen flasque model. -/
theorem relativeBettiDerivedSupportIso_hom_section :
    (relativeBettiDerivedSupportIso X O n hX).hom ≫
      (sectionComparison X (K X O) n 0 (supported_flasque X O)).hom =
    UQ.map (Z X O n).inv ≫ (relativeBettiToInjectiveSectionsIso n hX O).hom := by
  let b := UQ.map (Z X O n).inv
  let c := (relativeBettiToInjectiveSectionsIso n hX O).hom
  let d := (DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).app ((Γ X).mapCochainComplexPlus.obj (K X O)).obj
  let g := (H n).mapIso (gammaUnitIso X O)
  change (b ≫ c ≫ d.inv ≫ g.hom) ≫ (g.inv ≫ d.hom) = b ≫ c
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

variable (e : X ≅ X) (h : (Opens.map e.hom).obj O = O)

private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
local instance P_additive : (P X e).Additive where map_add := by intros; rfl

private abbrev a := invariantOpenSupportedInjectiveDeck e O h
private abbrev s := (QX X).map (a X O e h) ≫ (P X e).rightDerivedFunctorPlusUnit.app (K X O)

/-- The geometric action on the cohomology of derived support is induced by
the actual supported deck pullback, under the derived global comparison. -/
def invariantOpenDerivedSupportDeck :
    (H n).obj ((DΓ X).obj ((QX X).obj (K X O))) ⟶
      (H n).obj ((DΓ X).obj ((QX X).obj (K X O))) :=
  (H n).map ((DΓ X).map (s X O e h) ≫ (additiveDerivedGlobalPushforwardIso e).hom.app ((QX X).obj (K X O)))

private abbrev hf : MapsTo e.hom (O : Set X) (O : Set X) :=
  fun x hx => (congrArg (fun U : Opens X => x ∈ U) h).mpr hx
private abbrev r := relativeSingularCohomologyMap Q e.hom (hf X O e h) n
private abbrev p := (relativeOpenPresheafPullback e.hom O n).app (op ⊤) ≫
  (eqToHom (congrArg (fun V : Opens X => relativeCohomologyPresheaf Q X (V : Set X) n) h)).app (op ⊤)

private theorem topRelativeDeck :
    (Z X O n).inv ≫ p X O n e h = r X O n e h ≫ (Z X O n).inv := by
  let f := (Opens.inclusionTopIso X).hom
  let g := inverseImageOpenMap e.hom (⊤ : Opens X)
  let A := relativeOpenSubspace (O : Set X) (⊤ : Opens X)
  let hA : MapsTo f A (O : Set X) := fun _ hx => hx
  let hG : MapsTo g A A := fun x hx => hf X O e h hx
  have hP : p X O n e h = relativeSingularCohomologyMap Q g hG n :=
    relativeOpenPresheafPullback_cast e.hom O O h n ⊤
  rw [hP]
  change relativeSingularCohomologyMap Q f hA n ≫ relativeSingularCohomologyMap Q g hG n =
    r X O n e h ≫ relativeSingularCohomologyMap Q f hA n
  rw [relativeSingularCohomologyMap_comp Q g f hG hA, relativeSingularCohomologyMap_comp Q f e.hom hA _]
  apply relativeMap_congr
  rfl

/-- The actual relative Betti deck action equals the geometric supported
injective action in derived global cohomology. -/
theorem relativeBettiDerivedSupportIso_deck :
    UQ.map (r X O n e h) ≫ (relativeBettiDerivedSupportIso X O n hX).hom =
      (relativeBettiDerivedSupportIso X O n hX).hom ≫ invariantOpenDerivedSupportDeck X O n e h := by
  let b := UQ.map (Z X O n).inv
  let c := (relativeBettiToInjectiveSectionsIso n hX O).hom
  let l := (Γ X).mapCochainComplexPlus.map (a X O e h)
  let t := (DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).app ((Γ X).mapCochainComplexPlus.obj (K X O)).obj
  let v := (H n).map (gammaUnitIso X O).hom
  let w := (H n).map (QA.map l)
  let u := homologyMap l.hom (n : ℤ)
  let g := invariantOpenDerivedSupportDeck X O n e h
  let z := UQ.map (p X O n e h)
  have h₁ : UQ.map (r X O n e h) ≫ b = b ≫ z :=
    (UQ.map_comp _ _).symm.trans ((congrArg UQ.map (topRelativeDeck X O n e h).symm).trans (UQ.map_comp _ _))
  have h₂ : z ≫ c = c ≫ u := invariantOpenRelativeBettiToInjectiveSectionsIso_square e O n hX h
  have h₃ : u ≫ t.inv = t.inv ≫ w := (DerivedCategory.homologyFunctorFactors Ab (n : ℤ)).inv.naturality l.hom
  have h₄ : w ≫ v = v ≫ g := ((H n).map_comp _ _).symm.trans
    ((congrArg (H n).map (additiveDerivedGlobal_geometricPullback e (a X O e h)).symm).trans ((H n).map_comp _ _))
  change UQ.map (r X O n e h) ≫ (b ≫ c ≫ t.inv ≫ v) = (b ≫ c ≫ t.inv ≫ v) ≫ g
  calc
    _ = (UQ.map (r X O n e h) ≫ b) ≫ (c ≫ t.inv ≫ v) := (Category.assoc _ _ _).symm
    _ = b ≫ (z ≫ c) ≫ t.inv ≫ v := by rw [h₁]; simp only [Category.assoc]
    _ = b ≫ c ≫ (u ≫ t.inv) ≫ v := by rw [h₂]; simp only [Category.assoc]
    _ = b ≫ c ≫ t.inv ≫ (w ≫ v) := by rw [h₃]; simp only [Category.assoc]
    _ = _ := by rw [h₄]; simp only [Category.assoc]

#print axioms relativeBettiDerivedSupportIso_deck

end

end MumfordUpstream.InvariantOpenDerivedSupportBetti
