import MumfordUpstream.FiniteCoverAnalyticSheet
import MumfordUpstream.BettiPushforwardOpen

/-! # Restricting the actual projective Gysin map to a finite étale open -/

namespace MumfordUpstream.FiniteCoverProjectivePushforward

open CategoryTheory TopologicalSpace
open Mumford.Betti MumfordUpstream.BettiPushforwardOpen MumfordUpstream.RelativeSupportPullback
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverAnalyticSheet
open OAI.AlgebraicGeometry.Cycles.Functoriality.Covering.Construction
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportDualCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (Z : Type) [TopologicalSpace Z] (s : ℕ) := Basic.singularCohomology Q (TopCat.of Z) s
private abbrev Hc (Z : Type) [TopologicalSpace Z] (r : ℕ) := compactSupportedCohomology Q (TopCat.of Z) r

section Manifold

variable {d e : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [SecondCountableTopology M] [SecondCountableTopology N]
  [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin e → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M] [IsManifold 𝓘(ℂ, Fin e → ℂ) 1 N] [PathConnectedSpace M]

/-- The point map of a proper analytic local diffeomorphism is an actual
finite covering, with each fibre finite. -/
theorem coverOfProperAnalytic (p : TopCat.of M ⟶ TopCat.of N) (hp : IsProperMap p)
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω p) : FiniteCover p where
  covering := (covering_of_proper_localDiffeomorph p hp hl).1
  finiteFiber y := ((covering_of_proper_localDiffeomorph p hp hl).2 y).to_subtype

/-- The intrinsic Poincaré formula respects equality of the two model
dimensions, keeping the given native charted spaces on both sides. -/
theorem coverTrace_eval_of_dimension_eq (hde : d = e) (p : TopCat.of M ⟶ TopCat.of N)
    (hp : IsProperMap p) (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω p)
    (s r : ℕ) (hd : s + r = 2*d) (he : s+r = 2*e) (a : H M s) (b : Hc N r) :
    compactSupportEvaluation e (M := N) s r he
        (HomologicalComplex.homologyMap (trace (coverOfProperAnalytic p hp hl)) s a) b =
      compactSupportEvaluation d (M := M) s r hd a (compactSupportedCohomologyProperPullback Q p hp r b) := by
  subst e
  let : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace (Fin d → ℂ) N
  exact coverTrace_eval_of_isLocalDiffeomorph d (coverOfProperAnalytic p hp hl) hp hl r s hd a b

end Manifold

private abbrev top (X : Variety) := TopCat.of X.analyticSpace

variable {R X : Variety} (f : R.toOver ⟶ X.toOver) (V : Opens (top X))

private abbrev W := (Opens.map (pointsMap f)).obj V
private abbrev p := inverseImageOpenMap (pointsMap f) V
private abbrev hp := inverseImageOpenMap_isProperMap_of_compact (pointsMap f) V

/-- The restriction of the projective Betti class obtained by proper Gysin
agrees with the sum-over-lifts trace on the actual finite analytic open. -/
theorem restrict_pushforward_eq_coverTrace [PathConnectedSpace (W f V)]
    (hde : R.complexDimension = X.complexDimension)
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin R.complexDimension → ℂ) 𝓘(ℂ, Fin X.complexDimension → ℂ) ω (p f V))
    (s r : ℕ) (hR : s + r = 2 * R.complexDimension) (hX : s + r = 2 * X.complexDimension)
    (a : R.rationalCohomology s) :
    Functor.singularCohomologyPullback Q V.inclusion' s (pushforward f s s r hR hX a) =
      HomologicalComplex.homologyMap (trace (coverOfProperAnalytic (p f V) (hp f V) hl)) s
        (Functor.singularCohomologyPullback Q (W f V).inclusion' s a) := by
  rw [restrict_pushforward_eq_openPushforward f V (pointsMap f).hom.continuous.isProperMap (hp f V)]
  let hPD := Manifold.complexManifold_hasCanonicalPoincareDuality X.complexDimension (M := V)
  apply (Property.HasCanonicalPoincareDuality.cohomology_eq_iff_compactSupportEvaluation_eq
    X.complexDimension hPD s r hX _ _).mpr
  intro b
  rw [coverTrace_eval_of_dimension_eq hde (p f V) (hp f V) hl s r hR hX]
  exact openPushforward_eval f V (hp f V) s s r hR hX
    (Functor.singularCohomologyPullback Q (W f V).inclusion' s a) b

#print axioms coverOfProperAnalytic
#print axioms restrict_pushforward_eq_coverTrace

end

end MumfordUpstream.FiniteCoverProjectivePushforward
