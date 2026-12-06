import MumfordUpstream.AlgebraicTopFiltrationVanishing
import MumfordUpstream.ComplexConstantSectionPullback
import MumfordUpstream.ComplexSheafPushforwardComparison
import OAI.AlgebraicGeometry.Comparison.Betti.Analytic.De

/-! The ordinary algebraic truncation class realizes to the very same
analytic de Rham class after evaluating derived global sections. -/

namespace MumfordUpstream.AlgebraicTruncationAnalyticClass

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.ComplexDerivedGlobalRestriction
open MumfordUpstream.ComplexConstantSectionPullback
open MumfordUpstream.ExactDerivedPlusFullComparison
open MumfordUpstream.ComplexSheafPushforwardComparison Mumford.DeligneIntersectionComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Comparison.Betti.Analytic.De
open OAI.AlgebraicGeometry.Comparison.Betti.ShiftedHomSquare
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev V := ModuleCat.{0} ℂ
private abbrev Sh := ConstantSheafSections.ComplexSheaves
private abbrev Y := TopCat.of X.left
private abbrev A := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace X
private abbrev f : A X ⟶ Y X := Analytification.Base.analytificationMap X
private abbrev L₀ : Sh (Y X) ⥤ Sh (A X) := analytificationInverseImage X
private def adj₀ : L₀ X ⊣ direct (f X) := by
  change (analytificationInverseImage X) ⊣ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)
    (Analytification.Base.analytificationMap X))
  exact analytificationAdjunction X
private abbrev Γ (T : TopCat.{0}) := sections T

local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (Sh T) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} V := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) V).right_adjoint_additive
local instance : (L₀ X).Additive := analytificationInverseImageAdditive X
local instance : PreservesFiniteLimits (L₀ X) := analytificationInverseImagePreservesFiniteLimits X
local instance : PreservesFiniteColimits (L₀ X) := analytificationInverseImagePreservesFiniteColimits X

/-- The bounded-below model of the original algebraic truncation. -/
def algebraicTruncationPlus (r : ℕ) : CochainComplex.Plus (Sh (Y X)) :=
  ⟨algebraicTruncationComplexInt X r, r, AlgebraicTopFiltrationVanishing.truncation_isStrictlyGE X r⟩

/-- The actual analytic smooth forms, with the original integer indexing. -/
def analyticSmoothPlus : CochainComplex.Plus (Sh (A X)) := by
  refine ⟨analyticDeRhamSheafComplexInt X, 0, ?_⟩
  apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
  intro n hn
  apply HomologicalComplex.isZero_extend_X
  intro i hi
  have h : (i : ℤ) = n := by simpa [ComplexShape.embeddingUpIntGE] using hi
  omega

/-- The original algebraic-to-analytic cochain map restricted to the
original unshifted filtration on algebraic differential forms. -/
def algebraicTruncationToAnalytic (r : ℕ) :
    (L₀ X).mapCochainComplexPlus.obj (algebraicTruncationPlus X r) ⟶ analyticSmoothPlus X := by
  refine ⟨?_⟩
  change ((analytificationInverseImage X).mapHomologicalComplex (.up ℤ)).obj
    (algebraicTruncationComplexInt X r) ⟶ analyticDeRhamSheafComplexInt X
  exact ((analytificationInverseImage X).mapHomologicalComplex (.up ℤ)).map (algebraicTruncationInclusionInt X r) ≫
    algebraicToAnalyticSheafMapInt X

private abbrev rawAnalyticClass (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :=
  Analytic.De.algebraicToAnalyticCohomologyMap X n (algebraicTruncationClass X n r a)

theorem analyticTruncation_class (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :
    transport (L₀ X).mapDerivedCategory
      (exactFullSingleIso (L₀ X) (sectionsConstantPullbackIso (f X) (L₀ X) (adj₀ X)))
      (fullCochainComparison (L₀ X) (algebraicTruncationToAnalytic X r)) a =
    rawAnalyticClass X n r a ≫ (analyticDeRhamResolutionIso X).hom⟦(n : ℤ)⟧' := by
  let S := shiftFunctor (DerivedCategory (Smooth.SheafMap.AnalyticComplexSheaves X)) (n : ℤ)
  let F := (analytificationInverseImage X).mapDerivedCategory
  let QZ := DerivedCategory.Q (C := Sh (Y X))
  let QA := DerivedCategory.Q (C := Sh (A X))
  let K := algebraicTruncationComplexInt X r
  let M := Algebraic.Sheaves.algebraicDeRhamSheafComplexInt X
  let i := algebraicTruncationInclusionInt X r
  let b := algebraicToAnalyticSheafMapInt X
  let e := analyticDeRhamResolutionIso X
  let v := derivedAlgebraicToAnalyticForms X
  let P := (analytificationInverseImage X).mapHomologicalComplex (.up ℤ)
  rw [fullCochainComparison_eq]
  let u := derivedAnalytificationConstantIso X
  change transport F u ((analytificationInverseImage X).mapDerivedCategoryFactors.hom.app K ≫
    QA.map (P.map i ≫ b)) a = _
  have hraw : rawAnalyticClass X n r a = transport F u (v ≫ e.inv) (a ≫ (QZ.map i)⟦(n : ℤ)⟧') := by
    change u.inv ≫ F.map (a ≫ (QZ.map i)⟦(n : ℤ)⟧') ≫
      (F.commShiftIso (n : ℤ)).hom.app (QZ.obj M) ≫ S.map (v ≫ e.inv) = _
    simp only [transport,ShiftedHom.map,Category.assoc] <;> rfl
  have hfac : F.map (QZ.map i) ≫ (analytificationInverseImage X).mapDerivedCategoryFactors.hom.app M =
      (analytificationInverseImage X).mapDerivedCategoryFactors.hom.app K ≫ QA.map (P.map i) :=
    (analytificationInverseImage X).mapDerivedCategoryFactors.hom.naturality i
  have hcomp : F.map (QZ.map i) ≫ v = (analytificationInverseImage X).mapDerivedCategoryFactors.hom.app K ≫
      QA.map (P.map i ≫ b) := by
    change F.map (QZ.map i) ≫ (analytificationInverseImage X).mapDerivedCategoryFactors.hom.app M ≫
      QA.map b = _
    rw [reassoc_of% hfac,QA.map_comp]
  have hshift : ShiftedHom.map (a ≫ (QZ.map i)⟦(n : ℤ)⟧') F =
      ShiftedHom.map a F ≫ S.map (F.map (QZ.map i)) := by
    have hh := (F.commShiftIso (n : ℤ)).hom.naturality (QZ.map i)
    change F.map ((QZ.map i)⟦(n : ℤ)⟧') ≫ (F.commShiftIso (n : ℤ)).hom.app (QZ.obj M) =
      (F.commShiftIso (n : ℤ)).hom.app (QZ.obj K) ≫ S.map (F.map (QZ.map i)) at hh
    change F.map (a ≫ (QZ.map i)⟦(n : ℤ)⟧') ≫ (F.commShiftIso (n : ℤ)).hom.app (QZ.obj M) =
      (F.map a ≫ (F.commShiftIso (n : ℤ)).hom.app (QZ.obj K)) ≫ S.map (F.map (QZ.map i))
    rw [F.map_comp,Category.assoc,hh,Category.assoc]
  have hpost : S.map (F.map (QZ.map i)) ≫ S.map (v ≫ e.inv) ≫ S.map e.hom =
      S.map ((analytificationInverseImage X).mapDerivedCategoryFactors.hom.app K ≫ QA.map (P.map i ≫ b)) := by
    rw [← S.map_comp,← S.map_comp]
    simp only [Category.assoc,e.inv_hom_id,Category.comp_id,hcomp]
  rw [hraw]
  change u.inv ≫ ShiftedHom.map a F ≫
      S.map ((analytificationInverseImage X).mapDerivedCategoryFactors.hom.app K ≫ QA.map (P.map i ≫ b)) =
    (u.inv ≫ ShiftedHom.map (a ≫ (QZ.map i)⟦(n : ℤ)⟧') F ≫ S.map (v ≫ e.inv)) ≫ S.map e.hom
  rw [hshift]
  simp only [Category.assoc,hpost]

/-- The global cohomology class obtained from the same algebraic
truncation by the ordinary analytic de Rham comparison. -/
theorem evaluateAnalyticTruncation (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :
    constantGlobalUnit (Y X) ≫ derivedConstantSectionClass (Γ (Y X)) (algebraicTruncationPlus X r) n a ≫
      (DerivedCategory.Plus.homologyFunctor V n).map
        ((derivedSectionsPullback (f X) (L₀ X) (adj₀ X)).app (DerivedCategory.Plus.Q.obj (algebraicTruncationPlus X r)) ≫
          (Γ (A X)).rightDerivedFunctorPlus.map (plusCochainComparison (L₀ X)
            (algebraicTruncationToAnalytic X r))) =
      constantGlobalUnit (A X) ≫ derivedConstantSectionClass (Γ (A X)) (analyticSmoothPlus X) n
        (rawAnalyticClass X n r a ≫ (analyticDeRhamResolutionIso X).hom⟦(n : ℤ)⟧') := by
  have h := evaluatePullbackClass (f X) (L₀ X) (adj₀ X) (algebraicTruncationToAnalytic X r) a
  exact h.trans (congrArg (fun φ => constantGlobalUnit (A X) ≫
    derivedConstantSectionClass (Γ (A X)) (analyticSmoothPlus X) n φ) (analyticTruncation_class X n r a))

/-- The original algebraic-to-smooth cochain comparison sent through the
actual analytification adjunction. -/
def algebraicTruncationAnalyticDirectMap (r : ℕ) :=
  directAdjointCochainMap (f X) (L₀ X) (adj₀ X) (algebraicTruncationToAnalytic X r)

theorem evaluateAnalyticTruncation_direct (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :
    constantGlobalUnit (Y X) ≫ derivedConstantSectionClass (Γ (Y X)) (algebraicTruncationPlus X r) n a ≫
      (DerivedCategory.Plus.homologyFunctor V n).map
        (complexGlobalPushforwardMap (f X) (algebraicTruncationAnalyticDirectMap X r)) =
      constantGlobalUnit (A X) ≫ derivedConstantSectionClass (Γ (A X)) (analyticSmoothPlus X) n
        (rawAnalyticClass X n r a ≫ (analyticDeRhamResolutionIso X).hom⟦(n : ℤ)⟧') := by
  let C := algebraicTruncationPlus X r
  let d := algebraicTruncationToAnalytic X r
  let u := (L₀ X).rightDerivedFunctorPlusUnit.app C
  let : IsIso u := isIso_rightDerivedUnit_of_exact (L₀ X) C
  have hu : (rightUnitIso (L₀ X)).inv.app C = inv u := by
    apply (cancel_epi u).mp
    exact ((rightUnitIso (L₀ X)).app C).hom_inv_id.trans (IsIso.hom_inv_id u).symm
  have h : (derivedSectionsPullback (f X) (L₀ X) (adj₀ X)).app (DerivedCategory.Plus.Q.obj C) ≫
      (Γ (A X)).rightDerivedFunctorPlus.map (inv u ≫ DerivedCategory.Plus.Q.map d) =
      complexGlobalPushforwardMap (f X) (algebraicTruncationAnalyticDirectMap X r) :=
    derivedAdjointCochainMap_global (f X) (L₀ X) (adj₀ X) d
  have hd : plusCochainComparison (L₀ X) d = inv u ≫ DerivedCategory.Plus.Q.map d :=
    congrArg (· ≫ DerivedCategory.Plus.Q.map d) hu
  let e := constantGlobalUnit (Y X) ≫ derivedConstantSectionClass (Γ (Y X)) C (n : ℤ) a
  have h' := congrArg (fun g => e ≫ (DerivedCategory.Plus.homologyFunctor V (n : ℤ)).map g)
    ((congrArg (fun g => (derivedSectionsPullback (f X) (L₀ X) (adj₀ X)).app
      (DerivedCategory.Plus.Q.obj C) ≫ (Γ (A X)).rightDerivedFunctorPlus.map g) hd).trans h)
  simpa only [e,d,C,Category.assoc] using (h'.symm.trans (by
    simpa only [e,d,C,Category.assoc] using evaluateAnalyticTruncation X n r a))

def algebraicTruncationGlobalValue (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :
    (DerivedCategory.Plus.Q ⋙ (Γ (Y X)).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor V (n : ℤ)).obj (algebraicTruncationPlus X r) :=
  (constantGlobalUnit (Y X) ≫ derivedConstantSectionClass (Γ (Y X))
    (algebraicTruncationPlus X r) (n : ℤ) a) (1 : ℂ)

def analyticTruncationGlobalValue (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :
    (DerivedCategory.Plus.Q ⋙ (Γ (A X)).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor V (n : ℤ)).obj (analyticSmoothPlus X) :=
  (constantGlobalUnit (A X) ≫ derivedConstantSectionClass (Γ (A X))
    (analyticSmoothPlus X) (n : ℤ)
    (rawAnalyticClass X n r a ≫ (analyticDeRhamResolutionIso X).hom⟦(n : ℤ)⟧')) (1 : ℂ)

#print axioms analyticTruncation_class
#print axioms evaluateAnalyticTruncation
#print axioms evaluateAnalyticTruncation_direct

end
end MumfordUpstream.AlgebraicTruncationAnalyticClass
