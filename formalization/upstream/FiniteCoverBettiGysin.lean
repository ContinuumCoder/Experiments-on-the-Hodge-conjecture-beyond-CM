import MumfordUpstream.FiniteCoverTopOrientation
import MumfordUpstream.FiniteCoverRelativeProjection
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCupTrace
import OAI.AlgebraicTopology.Duality.Poincare.Manifold

/-! # The sum over lifts is the canonical proper Betti Gysin map -/

namespace MumfordUpstream.FiniteCoverBettiGysin

open CategoryTheory TopologicalSpace
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverRelativeTrace
open MumfordUpstream.FiniteCoverTopOrientation MumfordUpstream.FiniteCoverRelativeProjection
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportDualCohomology
open OAI.AlgebraicTopology.Duality.Poincare.ComplexManifoldTrace
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCupTrace.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCohomologyCup.Constructions
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (d : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [SecondCountableTopology M] [SecondCountableTopology N]
  [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 N] [PathConnectedSpace M]
  {p : TopCat.of M ⟶ TopCat.of N} (P : FiniteCover p) (hp : IsProperMap p)

private abbrev H (Z : Type) [TopologicalSpace Z] (s : ℕ) := Basic.singularCohomology Q (TopCat.of Z) s
private abbrev Hc (Z : Type) [TopologicalSpace Z] (r : ℕ) := compactSupportedCohomology Q (TopCat.of Z) r
private abbrev W (V : Opens N) := (Opens.map p).obj V

private theorem compactTrace_degree_cast {r s : ℕ} (h : r = s) (a : Hc M r) :
    eqToHom (congrArg (Hc N) h) (HomologicalComplex.homologyMap (compactTrace P) r a) =
      HomologicalComplex.homologyMap (compactTrace P) s (eqToHom (congrArg (Hc M) h) a) := by
  subst s
  rfl

/-- The ordinary sum-over-lifts trace has the defining Poincaré adjunction of
proper Gysin pushforward. Complex orientation fixes its normalization. -/
theorem coverTrace_eval (V : Opens N) (U : Opens (W (p := p) V))
    [PathConnectedSpace U] (e : V ≃ₜ U)
    (he : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 e)
    (hei : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 e.symm)
    (hco : ((TopCat.isoOfHomeo e).hom ≫ U.inclusion') ≫ inverseImageOpenMap p V = 𝟙 _)
    (hcl : IsClosed (U : Set (W (p := p) V))) (r s : ℕ) (hn : s + r = 2*d)
    (a : H M s) (b : Hc N r) :
    compactSupportEvaluation d (M := N) s r hn (HomologicalComplex.homologyMap (trace P) s a) b =
      compactSupportEvaluation d (M := M) s r hn a (compactSupportedCohomologyProperPullback Q p hp r b) := by
  have ht := compactTrace_preserves_top d P V U e he hei hco hcl
  have hrs : r + s = 2*d := by omega
  rw [← compactCohomologyRightCup_trace d (M := N) r s hrs,
    ← compactCohomologyRightCup_trace d (M := M) r s hrs,
    ← compactTrace_properPullbackCup P hp r s a b, compactTrace_degree_cast P hrs]
  exact ConcreteCategory.congr_hom ht _

/-- A map satisfying the canonical open Poincaré adjunction coincides with
the cochain trace. This criterion uses the actual duality isomorphism. -/
theorem coverTrace_eq_gysin (V : Opens N) (U : Opens (W (p := p) V))
    [PathConnectedSpace U] (e : V ≃ₜ U)
    (he : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 e)
    (hei : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 e.symm)
    (hco : ((TopCat.isoOfHomeo e).hom ≫ U.inclusion') ≫ inverseImageOpenMap p V = 𝟙 _)
    (hcl : IsClosed (U : Set (W (p := p) V))) (r s : ℕ) (hn : s + r = 2*d)
    (a : H M s) (gysin : H N s)
    (hg : ∀ b : Hc N r, compactSupportEvaluation d (M := N) s r hn gysin b =
      compactSupportEvaluation d (M := M) s r hn a (compactSupportedCohomologyProperPullback Q p hp r b)) :
    HomologicalComplex.homologyMap (trace P) s a = gysin := by
  let hPD := Manifold.complexManifold_hasCanonicalPoincareDuality d (M := N)
  apply (Property.HasCanonicalPoincareDuality.cohomology_eq_iff_compactSupportEvaluation_eq
    d hPD s r hn _ _).mpr
  intro b
  exact (coverTrace_eval d P hp V U e he hei hco hcl r s hn a b).trans (hg b).symm

#print axioms coverTrace_eval
#print axioms coverTrace_eq_gysin

end

end MumfordUpstream.FiniteCoverBettiGysin
