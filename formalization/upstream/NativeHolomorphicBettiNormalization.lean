import MumfordUpstream.CanonicalHolomorphicBettiRealization
import MumfordUpstream.NativeAnalyticBettiCohomology
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.Int

/-! The holomorphic-class and analytic smooth-class Betti maps agree
through the actual native inclusion of complexes. -/

namespace MumfordUpstream.NativeAnalyticBettiCohomology

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.AlgebraicTruncationAnalyticClass
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]
private abbrev T := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace X
private abbrev F := RegularSmoothness.NativeModel X
private abbrev Sh := TopCat.Sheaf (ModuleCat.{0} ℂ) (T X)
private abbrev Γ := Sheaf.Γ (Opens.grothendieckTopology (T X)) (ModuleCat.{0} ℂ)

local instance nativeHolomorphicBettiModulesDerived : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) :=
  HasDerivedCategory.standard _
local instance nativeHolomorphicBettiSheavesDerived : HasDerivedCategory.{1} (Sh X) :=
  HasDerivedCategory.standard _
local instance nativeHolomorphicBettiGlobalAdditive : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology (T X)) (ModuleCat.{0} ℂ)).right_adjoint_additive
local instance nativeHolomorphicBettiRealFinite : FiniteDimensional ℝ (F X) := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance nativeHolomorphicBettiChartedSpace : ChartedSpace (F X) (T X) :=
  inferInstanceAs (ChartedSpace (F X) (schemeComplexPoints X))
local instance nativeHolomorphicBettiIsManifold : IsManifold 𝓘(ℂ, F X) ∞ (T X) :=
  inferInstanceAs (IsManifold 𝓘(ℂ, F X) ∞ (schemeComplexPoints X))

variable [hMetric : MetrizableSpace (schemeComplexPoints X)] [StronglyLocallyContractibleSpace (T X)]
local instance nativeHolomorphicBettiMetrizable : MetrizableSpace (T X) := hMetric

/-- The native holomorphic inclusion as a map of bounded-below complexes. -/
def nativeHolomorphicSmoothPlus :
    nonnegativeCochainPlus (Holomorphic.SheafComplex.sheafComplex (F X) (T X)) ⟶ analyticSmoothPlus X :=
  ⟨Holomorphic.Int.holomorphicSmoothSheafMapInt X⟩

/-- The ordinary comparison on holomorphic representatives has the
native smooth Betti normalization for an actual complex scheme. -/
theorem holomorphicBettiIso_eq_nativeAnalytic (n : ℕ) :
    (holomorphicBettiIso (T X) (F X) n).hom =
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) (n : ℤ)).map
        ((Γ X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (nativeHolomorphicSmoothPlus X))) ≫
      (nativeAnalyticBettiIso X n).hom :=
  holomorphicBettiIso_eq_standardSmooth (T X) (F X) n

#print axioms holomorphicBettiIso_eq_nativeAnalytic

end
end MumfordUpstream.NativeAnalyticBettiCohomology
