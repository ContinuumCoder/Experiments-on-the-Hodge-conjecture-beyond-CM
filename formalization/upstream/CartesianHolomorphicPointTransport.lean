import MumfordUpstream.HolomorphicOpenImagePullback
import MumfordUpstream.CartesianNormalChartCoordinateMaps
import MumfordUpstream.AnalyticOpenAdjointSections

/-! Actual Zariski and Cartesian closed chart pullbacks evaluated in
the coordinates of an analytic normal chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {D Z X Y : Over complexBase}
  [IsIntegral D.left] [Smooth D.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (k : D ⟶ Z) (w : D ⟶ X) (f : Z ⟶ Y) (i : X ⟶ Y)
  [IsOpenImmersion f.left] [IsOpenImmersion w.left] (h : IsPullback k.left w.left f.left i.left)
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  (A : Opens (schemeComplexPoints Z)) (T : Opens (N × ℂ))

private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] := RegularSmoothness.NativeModel Z
private abbrev p := @schemeComplexPoints.map
private abbrev U (B : Opens (schemeComplexPoints Z)) := (openImageFunctor f).obj B
private abbrev C (B : Opens (schemeComplexPoints Z)) := preimageOpen i (U f B)

variable (e : Diffeomorph 𝓘(ℂ,E Z) 𝓘(ℂ,N × ℂ) A T ∞)
  (d : Diffeomorph 𝓘(ℂ,E D) 𝓘(ℂ,N) (preimageOpen k A) (normalZeroOpen T) ∞)
  (hN : ∀ z : preimageOpen k A, (e ⟨p k z.val,z.property⟩).val = ((d z).val,0))
  (B : Opens (schemeComplexPoints Z))

private abbrev V := openDiffeomorphImage e B
private abbrev W := openDiffeomorphImage d (preimageOpen k B)
private abbrev aMap := cartesianNormalAmbientMap f A T e B
private abbrev dMap := cartesianNormalDivisorMap k w f i h A T d B

theorem cartesianNormalAmbientPullback (q : ℕ)
    (a : DeRhamComplex.forms (E Y) (U f B) q) :
    HolomorphicPullback.pullback (openDiffeomorphInverse e B) (openDiffeomorphInverse_smooth e B) q
      ((AnalytifiedForm.analyticHolomorphicFormModuleSheaf Z q).val.map
        (eqToHom (congrArg op (preimage_openImage f B)))
        ((holomorphicExteriorToPushforward f q).val.app (op (U f B)) a)) =
    HolomorphicPullback.pullback (aMap f A T e B) (cartesianNormalAmbientMap_smooth f A T e B) q a := by
  rw [holomorphicOpenImagePullback, ← HolomorphicPullback.pullback_comp]
  rfl

theorem cartesianNormalDivisorPullback (q : ℕ)
    (a : DeRhamComplex.forms (E X) (C f i B) q) :
    HolomorphicPullback.pullback (openDiffeomorphInverse d (preimageOpen k B))
      (openDiffeomorphInverse_smooth d (preimageOpen k B)) q (analyticClosedChartFormPullback k w f i h B q a) =
    HolomorphicPullback.pullback (dMap k w f i h A T d B)
      (cartesianNormalDivisorMap_smooth k w f i h A T d B) q a := by
  rw [holomorphicClosedChartPullback, ← HolomorphicPullback.pullback_comp]
  rfl

include hN in
theorem cartesianNormalReadoutPoint (y : preimageOpen k A) (hy : y.val ∈ preimageOpen k B) :
    openDiffeomorphReadoutPoint e B ⟨p k y.val,y.property⟩ hy =
      cartesianNormalHorizontalMap k A T e d hN B
        (openDiffeomorphReadoutPoint d (preimageOpen k B) y hy) :=
  Subtype.ext (hN y)

#print axioms cartesianNormalAmbientPullback
#print axioms cartesianNormalDivisorPullback
#print axioms cartesianNormalReadoutPoint

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
