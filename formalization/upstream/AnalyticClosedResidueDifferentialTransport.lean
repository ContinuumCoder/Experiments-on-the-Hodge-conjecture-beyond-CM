import MumfordUpstream.AnalyticClosedChartFormTransport
import MumfordUpstream.HolomorphicFormChartTransport

/-! A signed identity in normal coordinates gives the same identity on
the actual closed preimage chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.HolomorphicFormChartTransport
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

variable {D Z X Y : Over complexBase}
  [IsIntegral D.left] [Smooth D.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (k : D ⟶ Z) (w : D ⟶ X) (f : Z ⟶ Y) (i : X ⟶ Y)
  [IsOpenImmersion f.left] [IsOpenImmersion w.left] (h : IsPullback k.left w.left f.left i.left)
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  (B : Opens (schemeComplexPoints Z)) (T : Opens N)

private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev V := preimageOpen i ((openImageFunctor f).obj B)
private abbrev K := preimageOpen k B

variable (d : Diffeomorph 𝓘(ℂ,E D) 𝓘(ℂ,N) (K k B) T ∞)

private abbrev p (q : ℕ) := HolomorphicPullback.pullback d.symm d.symm.contMDiff q
private abbrev F (q : ℕ) := analyticClosedChartFormPullback k w f i h B q

theorem analyticClosedResidueDifferentialTransport (q : ℕ)
    (a : DeRhamComplex.forms (E X) (V f i B) q)
    (b : DeRhamComplex.forms (E X) (V f i B) (q+1))
    (he : p k B T d (q+1) (F k w f i h B (q+1) b) =
      -DeRhamComplex.differential N T q (p k B T d q (F k w f i h B q a))) :
    b = -DeRhamComplex.differential (E X) (V f i B) q a := by
  let p₁ := p k B T d (q+1)
  let F₀ := F k w f i h B q
  let F₁ := F k w f i h B (q+1)
  have hp : Function.Injective p₁ :=
    Function.LeftInverse.injective (holomorphicPullback_diffeomorph_symm d.symm (q+1))
  apply (hp.comp (analyticClosedChartFormPullback_injective k w f i h B (q+1)))
  change p₁ (F₁ b) = p₁ (F₁ (-DeRhamComplex.differential (E X) (V f i B) q a))
  let dX := DeRhamComplex.differential (E X) (V f i B) q
  let dD := DeRhamComplex.differential (E D) (K k B) q
  have hn : F₁ (-dX a) = -(F₁ (dX a)) := analyticClosedChartFormPullback_neg k w f i h B (q+1) (dX a)
  have hD : F₁ (dX a) = dD (F₀ a) := analyticClosedChartFormPullback_d k w f i h B q a
  have hP := HolomorphicPullback.pullback_differential d.symm d.symm.contMDiff q (F₀ a)
  exact he.trans ((congrArg Neg.neg hP).trans
    ((p₁.map_neg (dD (F₀ a))).symm.trans (congrArg p₁ (hn.trans (congrArg Neg.neg hD)).symm)))

#print axioms analyticClosedResidueDifferentialTransport

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
