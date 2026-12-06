import MumfordUpstream.AlgebraicTruncationAnalyticClass
import MumfordUpstream.AdditiveHolomorphicBettiReadout
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.Int

/-! The ordinary algebraic truncation reaches the smooth comparison
through the actual holomorphic complex on the analytic site. -/

namespace MumfordUpstream.AlgebraicTruncationAnalyticClass

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.ComplexDerivedGlobalRestriction
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4100000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Sh := ConstantSheafSections.ComplexSheaves
private abbrev Y (X : Over complexBase) := TopCat.of X.left
private abbrev T := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace
private abbrev f (X : Over complexBase) : T X ⟶ Y X := Analytification.Base.analytificationMap X
private abbrev L (X : Over complexBase) := Analytic.De.analytificationInverseImage X

local instance (X : Over complexBase) : (L X).Additive := Analytic.De.analytificationInverseImageAdditive X
local instance (X : Over complexBase) : CategoryTheory.Limits.PreservesFiniteLimits (L X) :=
  Analytic.De.analytificationInverseImagePreservesFiniteLimits X
local instance (X : Over complexBase) : CategoryTheory.Limits.PreservesFiniteColimits (L X) :=
  Analytic.De.analytificationInverseImagePreservesFiniteColimits X

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev F := RegularSmoothness.NativeModel X
private def adj : L X ⊣ direct (f X) := Analytic.De.analytificationAdjunction X
def nativeHolomorphicPlus : CochainComplex.Plus (Sh (T X)) := by
  let K := Holomorphic.Int.analyticHolomorphicSheafComplexInt X
  refine ⟨K,0,?_⟩
  apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
  intro i hi
  apply HomologicalComplex.isZero_extend_X
  intro n hn
  have h : (n : ℤ) = i := by simpa [ComplexShape.embeddingUpIntGE] using hn
  omega

def holomorphicToAnalyticPlus : nativeHolomorphicPlus X ⟶ analyticSmoothPlus X :=
  ⟨Holomorphic.Int.holomorphicSmoothSheafMapInt X⟩

def algebraicTruncationToHolomorphic (r : ℕ) :
    (L X).mapCochainComplexPlus.obj (algebraicTruncationPlus X r) ⟶ nativeHolomorphicPlus X :=
  ⟨((L X).mapHomologicalComplex (.up ℤ)).map (algebraicTruncationInclusionInt X r) ≫
    Holomorphic.Int.algebraicToHolomorphicSheafMapInt X⟩

def algebraicTruncationHolomorphicDirectMap (r : ℕ) :
    algebraicTruncationPlus X r ⟶ (direct (f X)).mapCochainComplexPlus.obj (nativeHolomorphicPlus X) := by
  letI : (L X).Additive := Analytic.De.analytificationInverseImageAdditive X
  letI : CategoryTheory.Limits.PreservesFiniteLimits (L X) :=
    Analytic.De.analytificationInverseImagePreservesFiniteLimits X
  letI : CategoryTheory.Limits.PreservesFiniteColimits (L X) :=
    Analytic.De.analytificationInverseImagePreservesFiniteColimits X
  exact directAdjointCochainMap (f X) (L X) (adj X) (algebraicTruncationToHolomorphic X r)

/-- The inclusion of holomorphic into smooth forms preserves the
literal analytification of each algebraic truncated cochain. -/
theorem algebraicTruncationHolomorphicDirectMap_comp (r : ℕ) :
    algebraicTruncationHolomorphicDirectMap X r ≫
        (direct (f X)).mapCochainComplexPlus.map (holomorphicToAnalyticPlus X) =
      algebraicTruncationAnalyticDirectMap X r := by
  have h : algebraicTruncationToHolomorphic X r ≫ holomorphicToAnalyticPlus X =
      algebraicTruncationToAnalytic X r := by
    apply (CochainComplex.Plus.ι (Sh (T X))).map_injective
    change (((L X).mapHomologicalComplex (.up ℤ)).map (algebraicTruncationInclusionInt X r) ≫
      Holomorphic.Int.algebraicToHolomorphicSheafMapInt X) ≫
        Holomorphic.Int.holomorphicSmoothSheafMapInt X =
      ((L X).mapHomologicalComplex (.up ℤ)).map (algebraicTruncationInclusionInt X r) ≫
        Analytic.De.algebraicToAnalyticSheafMapInt X
    rw [Category.assoc,Holomorphic.Int.algebraicToHolomorphicSheafMapInt_factorization]
  unfold algebraicTruncationHolomorphicDirectMap algebraicTruncationAnalyticDirectMap directAdjointCochainMap
  rw [Category.assoc,← Functor.map_comp,h]
  rfl

#print axioms algebraicTruncationHolomorphicDirectMap_comp

end
end MumfordUpstream.AlgebraicTruncationAnalyticClass
