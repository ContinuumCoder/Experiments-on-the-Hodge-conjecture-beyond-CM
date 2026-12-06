import MumfordUpstream.AlgebraicTruncationHolomorphicDirect
import MumfordUpstream.NativeHolomorphicBettiNormalization
import MumfordUpstream.HypercohomologyPushforwardFactorization

/-! The actual holomorphic realization of an algebraic truncated
class has the Betti class supplied by the ordinary algebraic comparison. -/

namespace MumfordUpstream.AlgebraicTruncationAnalyticClass

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.CanonicalHolomorphicBettiRealization
open MumfordUpstream.ComplexDerivedGlobalRestriction
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.NativeAnalyticBettiCohomology
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev T := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace
private abbrev Z (X : Over complexBase) := TopCat.of X.left
private abbrev p (X : Over complexBase) : T X ⟶ Z X := Analytification.Base.analytificationMap X
private abbrev Γ (U : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology U) C
private abbrev Γ₀ (U : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology U) B

local instance nativeHoloReadoutCompDerived : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance nativeHoloReadoutAdditiveDerived : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance nativeHoloReadoutCompSheaf (U : TopCat.{0}) : HasDerivedCategory.{1} (U.Sheaf C) :=
  HasDerivedCategory.standard _
local instance nativeHoloReadoutAdditiveSheaf (U : TopCat.{0}) : HasDerivedCategory.{1} (U.Sheaf B) :=
  HasDerivedCategory.standard _
local instance nativeHoloReadoutΓ (U : TopCat.{0}) : (Γ U).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology U) C).right_adjoint_additive
local instance nativeHoloReadoutΓ₀ (U : TopCat.{0}) : (Γ₀ U).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology U) B).right_adjoint_additive
private abbrev Q (U : TopCat.{0}) := DerivedCategory.Plus.Q (C := U.Sheaf C)

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]
private abbrev F := RegularSmoothness.NativeModel X
local instance nativeHoloReadoutFiniteReal : FiniteDimensional ℝ (F X) := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance nativeHoloReadoutChart : ChartedSpace (F X) (T X) :=
  inferInstanceAs (ChartedSpace (F X) (schemeComplexPoints X))
local instance nativeHoloReadoutManifold : IsManifold 𝓘(ℂ, F X) ∞ (T X) :=
  inferInstanceAs (IsManifold 𝓘(ℂ, F X) ∞ (schemeComplexPoints X))
variable [hMetric : MetrizableSpace (schemeComplexPoints X)] [StronglyLocallyContractibleSpace (T X)]
local instance nativeHoloReadoutMetrizable : MetrizableSpace (T X) := hMetric

private abbrev H (n : ℕ) := DerivedCategory.Plus.homologyFunctor C n
private abbrev H₀ (n : ℕ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev K (r : ℕ) := algebraicTruncationPlus X r
private abbrev b (r : ℕ) := algebraicTruncationHolomorphicDirectMap X r
private abbrev s (r : ℕ) := algebraicTruncationAnalyticDirectMap X r
private abbrev e := holomorphicToAnalyticPlus X

private theorem holomorphicGlobalReadout_comp (n r : ℕ) :
    (H n).map (complexGlobalPushforwardMap (p X) (b X r)) ≫
      (H n).map ((Γ (T X)).rightDerivedFunctorPlus.map ((Q (T X)).map (e X))) =
    (H n).map (complexGlobalPushforwardMap (p X) (s X r)) := by
  have h := hypercohomologyAlongPushforward_postcomp (direct (p X)) (Γ (Z X)) (Γ (T X))
    (complexPushforwardSectionsIso (p X)) n (b X r) (e X)
  have hn := congrArg
    (hypercohomologyAlongPushforward (direct (p X)) (Γ (Z X)) (Γ (T X))
      (complexPushforwardSectionsIso (p X)) n)
    (algebraicTruncationHolomorphicDirectMap_comp X r)
  exact h.symm.trans hn

theorem evaluateHolomorphicTruncation_Betti (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :
    (holomorphicBettiIso (T X) (F X) n).hom
      ((H n).map (complexGlobalPushforwardMap (p X) (b X r)) (algebraicTruncationGlobalValue X n r a)) =
    Smooth.ReferenceCongruence.bettiDownEquiv X n
      (Algebraic.Map.algebraicDeRhamBettiMap X n (algebraicTruncationClass X n r a)) := by
  let φ := (H n).map (complexGlobalPushforwardMap (p X) (b X r))
  let γ := (H n).map ((Γ (T X)).rightDerivedFunctorPlus.map ((Q (T X)).map (e X)))
  let x := algebraicTruncationGlobalValue X n r a
  let ψ := (H n).map (complexGlobalPushforwardMap (p X) (s X r))
  let η := (nativeAnalyticBettiIso X n).hom
  have hm := holomorphicBettiIso_eq_nativeAnalytic X n
  have h : γ (φ x) = analyticTruncationGlobalValue X n r a := by
    have h' : γ (φ x) = ψ x := ConcreteCategory.congr_hom (holomorphicGlobalReadout_comp X n r) x
    have h'' : ψ x = analyticTruncationGlobalValue X n r a := by
      have hv := ConcreteCategory.congr_hom (evaluateAnalyticTruncation_direct X n r a) (1 : ℂ)
      simpa only [ψ,x,algebraicTruncationGlobalValue,analyticTruncationGlobalValue,
        ConcreteCategory.comp_apply] using hv
    exact h'.trans h''
  change (holomorphicBettiIso (T X) (F X) n).hom (φ x) = _
  rw [hm]
  change η (γ (φ x)) = _
  rw [h]
  exact nativeAnalyticBettiIso_algebraicTruncation X n r a

theorem evaluateAdditiveHolomorphicTruncation_Betti (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :
    (additiveHolomorphicBettiIso (T X) (F X) n).hom
      ((H₀ n).map (additiveGlobalPushforwardMap (p X) (b X r))
        ((complexUnderlyingHypercohomologyIso (Z X) (K X r) n).hom (algebraicTruncationGlobalValue X n r a))) =
    Smooth.ReferenceCongruence.bettiDownEquiv X n
      (Algebraic.Map.algebraicDeRhamBettiMap X n (algebraicTruncationClass X n r a)) := by
  let z := algebraicTruncationGlobalValue X n r a
  let y := (H n).map (complexGlobalPushforwardMap (p X) (b X r)) z
  let t := complexUnderlyingHypercohomologyIso (T X) (nativeHolomorphicPlus X) n
  let v := (holomorphicBettiIso (T X) (F X) n).hom
  have hy := complexUnderlyingHypercohomologyIso_pushforward_readout (p X) (b X r) n z y rfl
  rw [hy]
  change v (t.inv (t.hom y)) = _
  have hz : t.inv (t.hom y) = y := Iso.hom_inv_id_apply t y
  exact (congrArg (fun x => v x) hz).trans (evaluateHolomorphicTruncation_Betti X n r a)

#print axioms evaluateAdditiveHolomorphicTruncation_Betti

end
end MumfordUpstream.AlgebraicTruncationAnalyticClass
