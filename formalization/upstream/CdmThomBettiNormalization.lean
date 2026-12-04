import MumfordUpstream.IsolatedHypersurfaceBettiSupport
import MumfordUpstream.CubicNormalizedIntrinsicDeck
import MumfordUpstream.CdmSmoothProjectiveHypersurface
import MumfordUpstream.SaitoProjectiveAnalyticIHVariation
import MumfordUpstream.PureHodgeTransport
import MumfordUpstream.RelativeBettiCoefficientExtension

/-! The regular normalization of the shifted-dual support map is an
equality of the two ordinary degree-two constant augmentations. -/

namespace MumfordUpstream.IsolatedHypersurfaceBettiSupport

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.SingleDegreeNormalization
open MumfordUpstream.DerivedDeligneImageAugmentation
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.DerivedGlobalDeckShift MumfordUpstream.RationalOrientationSheaf
open MumfordUpstream.PureDerivedPullback
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.SupportedSingularCohomologySheaf
open MumfordUpstream.SaitoAlgebraicBettiLocalization MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open MumfordUpstream.HodgeFiltrationVariation MumfordUpstream.PureHodgeTransport
open MumfordUpstream.RelativeBettiCoefficientExtension
open MumfordUpstream.CubicDivisorLocalOrientation (normalLineOrientation)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.RationalLocalPurity.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (Y : TopCat.{0}) := Sheaf (Opens.grothendieckTopology Y) Ab
private abbrev M := ModuleCat.{0} ℚ
private abbrev V (Y : TopCat.{0}) := rationalSheafForget Y
private abbrev Cst (Y : TopCat.{0}) := constantSheaf (Opens.grothendieckTopology Y) Ab
private abbrev q := AddCommGrpCat.of ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

local instance normalDerivedAdditiveSheaves (Y : TopCat.{0}) :
    HasDerivedCategory (AS Y) := HasDerivedCategory.standard _
local instance normalDerivedAdditiveTopSheaves (Y : TopCat.{0}) :
    HasDerivedCategory (Y.Sheaf Ab) := HasDerivedCategory.standard _
local instance normalDerivedRationalSheaves (Y : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves Y) := HasDerivedCategory.standard _
local instance normalDerivedAdditiveGroups : HasDerivedCategory Ab := HasDerivedCategory.standard _
private abbrev H2 (Y : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (AS Y) 2
local instance normalRationalFilteredColimits :
    PreservesFilteredColimitsOfSize.{0, 0} (forget M) :=
  preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
local instance normalRationalSheafification (Y : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology Y) M :=
  HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance normalConstantAdditive (Y : TopCat.{0}) : (Cst Y).Additive :=
  inferInstanceAs ((constantSheaf (Opens.grothendieckTopology Y) Ab).Additive)
local instance normalConstantLeft (Y : TopCat.{0}) : (Cst Y).IsLeftAdjoint :=
  (constantSheafAdj (Opens.grothendieckTopology Y) Ab
    (isTerminalTop : IsTerminal (⊤ : Opens Y))).isLeftAdjoint
local instance normalConstantLimits (Y : TopCat.{0}) : PreservesFiniteLimits (Cst Y) :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const (Opens Y)ᵒᵖ ⋙
    presheafToSheaf (Opens.grothendieckTopology Y) Ab))
local instance (priority := 2000) normalShiftOfRightDerived {A B : Type*}
    [Category A] [Category B] [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift F

variable {Y Z R : TopCat.{0}} (i : Z ⟶ Y) (j : R ⟶ Z) (hj : Topology.IsOpenEmbedding j)

private abbrev K := (DerivedCategory.Plus.singleFunctor Ab 0).obj q
private abbrev B (Y : TopCat.{0}) := (V Y).rightDerivedFunctorPlus.obj (constantRationalComplex Y)
private abbrev shift (Y : TopCat.{0}) := shiftFunctor (DerivedCategory.Plus (AS Y)) (-2 : ℤ)

private def constantFamily (Y : TopCat.{0}) :
    B Y ≅ (Cst Y).rightDerivedFunctorPlus.obj K :=
  rightDerivedSingleTransport (V Y) (rationalSheafForgetConstantIso Y) 0 ≪≫
    (rightDerivedSingleTransport (Cst Y) (Iso.refl ((Cst Y).obj q)) 0).symm

private def constantShift (Y : TopCat.{0}) :
    (Cst Y).rightDerivedFunctorPlus.obj (K⟦(-2 : ℤ)⟧) ≅ (shift Y).obj (B Y) :=
  (((Cst Y).rightDerivedFunctorPlus.commShiftIso (-2 : ℤ)).app K) ≪≫
    (shift Y).mapIso (constantFamily Y).symm

private def degreeTwoConstant :
    (DerivedCategory.Plus.homologyFunctor Ab 2).obj (K⟦(-2 : ℤ)⟧) ≅ q :=
  (((DerivedCategory.Plus.homologyFunctor Ab 0).shiftIso (-2 : ℤ) 2 0 (by decide)).app K) ≪≫
    (singleCohomologyIso Ab 0).app q

private def degreeTwoConstantFamily (Y : TopCat.{0}) :
    (H2 Y).obj ((Cst Y).rightDerivedFunctorPlus.obj (K⟦(-2 : ℤ)⟧)) ≅ (Cst Y).obj q :=
  (derivedExactCohomologyNatIso (Cst Y) 2).app (K⟦(-2 : ℤ)⟧) ≪≫
    (Cst Y).mapIso degreeTwoConstant

/-- The genuine constant augmentation in normal degree two on the
ambient direct image of the closed Deligne object. -/
def sourceNormalAugmentation (d : ℕ) (hd : 1 ≤ d) :
    (V Y).obj (constantRationalSheaf Y) ⟶ (H2 Y).obj (shiftedIntersectionComplex i j hj d) :=
  (rationalSheafForgetConstantIso Y).hom ≫ (degreeTwoConstantFamily Y).inv ≫
    (H2 Y).map ((constantShift Y).hom ≫ (shift Y).map
      ((V Y).rightDerivedFunctorPlus.map (deligneImageConstantAugmentation j hj i d hd)))

variable [T2Space Y] [∀ W : Opens Y, ParacompactSpace W]
  (O : Opens Y)
  (hBasis : ∀ (x : Y) (W : Opens Y), x ∈ W →
    ∃ V₀ : Opens Y, x ∈ V₀ ∧ ContractibleSpace V₀ ∧ V₀ ≤ W)

private abbrev Ksupport : CochainComplex.Plus (AS Y) :=
  ⟨supportedInjectiveComplex Y O, ⟨0, inferInstance⟩⟩

private abbrev relativeNormalSheaf (W : TopCat.{0}) [T2Space W] (U : Opens W) :
    RationalSheaves W := relativeOpenCohomologySheaf W U 2

/-- The literal relative rational class in the associated sheaf gives
the same normal degree-two section in the supported resolution. -/
def targetNormalAugmentation
    (s : (relativeNormalSheaf Y O).presheaf.obj (op ⊤)) :
    (V Y).obj (constantRationalSheaf Y) ⟶ (H2 Y).obj (ambientSupportedComplex O) :=
  (V Y).map (sectionConstantMap _ s) ≫
    (relativeBettiToSupportedCohomologySheafIso Y (fun _W => inferInstance) O 2).hom ≫
    HomologicalComplex.homologyMap (SingularFlasqueModel.Singular.supportedSingularToInjectiveComplex Y hBasis O) 2 ≫
    ((DerivedCategory.homologyFunctorFactors (AS Y) 2).app (Ksupport O).obj).inv

/-- On the regular ambient open the shifted-dual arrow sends the
constant unit to the positive complex Thom section. -/
def RestrictsToNormalAugmentation (d : ℕ) (hd : 1 ≤ d) (W : Opens Y)
    (s : (relativeNormalSheaf Y O).presheaf.obj (op ⊤))
    (f : shiftedIntersectionComplex i j hj d ⟶ ambientSupportedComplex O) : Prop :=
  let R₀ := W.isOpenEmbedding.sheafPullback Ab
  R₀.map (sourceNormalAugmentation i j hj d hd) ≫ R₀.map ((H2 Y).map f) =
    R₀.map (targetNormalAugmentation O hBasis s)

private abbrev complementOfClosed (hi : Topology.IsClosedEmbedding i) : Opens Y :=
  ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩

private def relativeOrientationStalk (hi : Topology.IsClosedEmbedding i) (y : Y) :
    (relativeNormalSheaf Y (complementOfClosed i hi)).presheaf.stalk y ≅
      (relativeCohomologyPresheaf Q Y (Set.range i)ᶜ 2).stalk y := by
  let P := relativeCohomologyPresheaf Q Y (Set.range i)ᶜ 2
  let J := Opens.grothendieckTopology Y
  let u := toSheafify J P
  let g := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) y).map u
  let hg : IsIso g := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (X := Y) y (ModuleCat.{0} ℚ) P
  exact (@asIso _ _ _ _ g hg).symm

/-- The positivity condition is expressed in the actual ordinary
relative stalk and the complex normal line at every point of the
prescribed regular open. -/
def IsPositiveNormalSection (hi : Topology.IsClosedEmbedding i) (W : Opens Y)
    (s : (relativeNormalSheaf Y (complementOfClosed i hi)).presheaf.obj (op ⊤)) : Prop :=
  ∀ z : Z, i z ∈ W →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (T : ImmersionNormalPair E ℂ i z),
      (relativeOrientationStalk i hi (i z)).hom
        ((relativeNormalSheaf Y (complementOfClosed i hi)).presheaf.germ
          ⊤ (i z) (by trivial) s) =
      (T.normalStalkCohomologyIso 2).hom normalLineOrientation

private def excludedPoints {Y : TopCat.{0}} [T2Space Y] (X : Set Y)
    {r : ℕ} (p : Fin r → Y) : Opens (TopCat.of X) :=
  ⟨((Subtype.val : X → Y) ⁻¹' Set.range p)ᶜ,
    ((Set.finite_range p).isClosed.preimage continuous_subtype_val).isOpen_compl⟩

/-- The closed hypersurface and its marked regular open are realized
in the given ambient algebraic atlas and the actual ambient Betti
pair. These are geometric data, so the two cohomology theories use
the same embedding and the same open subset. -/
structure MarkedSupportGeometry {Y Z R : TopCat.{0}} [T2Space Y]
    [ChartedSpace (Fin 5 → ℂ) Y] (i : Z ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (j : R ⟶ Z) (A : ProjectiveAlgebraicAtlas Y 5)
    (X : Set Y) {r : ℕ} (p : Fin r → Y) (W : Opens Y) where
  pair : AlgebraicPair Y (complementOfClosed i hi : Set Y)
  ambient_eq : pair.ambient = A.algebraic
  points (y : Y) : schemeComplexPoints.map (eqToHom ambient_eq) (pair.coordinates y) = A.points y
  hypersurface : SmoothProjectiveHypersurface pair
  whole : Z ≅ TopCat.of X
  regular : R ≅ TopCat.of (excludedPoints X p)
  ambient (z : Z) : (whole.hom z).val = i z
  openSquare : j ≫ whole.hom = regular.hom ≫ (excludedPoints X p).inclusion'
  regularSubset (z : Z) : i z ∈ W ↔ z ∈ Set.range j

private def readoutOfMarkedSupport {Y Z R : TopCat.{0}} [T2Space Y]
    [ChartedSpace (Fin 5 → ℂ) Y] (i : Z ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (j : R ⟶ Z) (hj : Topology.IsOpenEmbedding j) (A : ProjectiveAlgebraicAtlas Y 5)
    (X : Set Y) {r : ℕ} (p : Fin r → Y) (W : Opens Y)
    (G : MarkedSupportGeometry i hi j A X p W) (H : AbsoluteIntersectionHodgeReadout) :
    OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure.Pure
      (rationalIntersectionCohomology j hj 4 4) 4 :=
  pullbackPure (rationalIntersectionCohomologyHomeomorphism
    j (excludedPoints X p).inclusion' hj (excludedPoints X p).isOpenEmbedding
    G.regular G.whole G.openSquare 4 4) (H A X p)

/-- Chen, Dirks and Mustaţă's shifted dual support morphism, in the
ordinary Betti realization in degree six. The Tate twist increases the
Hodge level by one. On the regular hypersurface it is the ordinary
positive normal Thom map. -/
def ShiftedDualHodgeSupport (H : AbsoluteIntersectionHodgeReadout)
    (L : HodgeFiltrationReadout) : Prop :=
  ∀ {Y Z R : TopCat.{0}} [T2Space Y] [ChartedSpace (Fin 5 → ℂ) Y]
    [∀ W : Opens Y, ParacompactSpace W]
    (i : Z ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (j : R ⟶ Z) (hj : Topology.IsOpenEmbedding j)
    (A : ProjectiveAlgebraicAtlas Y 5) (X : Set Y) {r : ℕ} (p : Fin r → Y) (W : Opens Y)
    (G : MarkedSupportGeometry i hi j A X p W)
    (hBasis : ∀ (x : Y) (V₀ : Opens Y), x ∈ V₀ →
      ∃ V₁ : Opens Y, x ∈ V₁ ∧ ContractibleSpace V₁ ∧ V₁ ≤ V₀)
    (s : (relativeNormalSheaf Y (complementOfClosed i hi)).presheaf.obj (op ⊤)),
    IsPositiveNormalSection i hi W s →
    ∃ f : shiftedIntersectionComplex i j hj 4 ⟶ ambientSupportedComplex (complementOfClosed i hi),
      RestrictsToNormalAugmentation i j hj (complementOfClosed i hi) hBasis 4 (by decide) W s f ∧
      ∀ k : ℤ,
        (pureFiltration (readoutOfMarkedSupport i hi j hj A X p W G H) k).map
          ((relativeCohomologyCoefficientMap ℂ Y (complementOfClosed i hi : Set Y) 6).comp
            ((supportRationalMap i j hj (complementOfClosed i hi) hBasis 4 4 f).baseChange ℂ)) ≤
          L.onSupport G.pair 6 (k + 1)

#print axioms sourceNormalAugmentation
#print axioms targetNormalAugmentation

end
end MumfordUpstream.IsolatedHypersurfaceBettiSupport
