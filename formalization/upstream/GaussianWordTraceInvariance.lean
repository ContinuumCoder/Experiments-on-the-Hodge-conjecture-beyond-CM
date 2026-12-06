import MumfordUpstream.ComplexSpanningInvariance
import MumfordUpstream.GaussianProjectedWordRotations
import MumfordUpstream.GaussianOrderedRotations
import MumfordUpstream.CurveProductLift

/-! The rational classes used in the Gaussian trace inherit the
invariance of the sixteen marked words. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicTopology.Cohomology.Singular
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.Betti Mumford.Cubic Mumford.CyclicPeriodField Mumford.AbelianProducts
open Mumford.QuaternionHodgeStructure Mumford.QuaternionTriple
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.ComplexSpanningInvariance
open MumfordUpstream.GaussianWeierstrassPointQuotient
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

private abbrev K := PrimitiveDeckField .gaussian
private abbrev ζ := positivePrimitiveDeckRoot .gaussian
private abbrev hζ := (positivePrimitiveDeckRoot_isPrimitive .gaussian).pow_eq_one
private abbrev V (p : IncidenceIndex → ℂ) (hp : Function.Injective p) := compactPeriodVariety .gaussian p hp
private abbrev C (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (V p hp) gaussianEllipticFactor
private abbrev P (p : IncidenceIndex → ℂ) (hp : Function.Injective p) := productOfCurves (C p hp)

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev ε := Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ
private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- A compact lift of the open action, as a permutation followed by the
matching rotations, on the original projective product. -/
def gaussianCompactWordAction (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver) (g : OrderedRotations) :
    (P p hp).toOver ⟶ (P p hp).toOver :=
  curveProductPermutation (C p hp) (auxiliaryCubePermutation g.1)
      (auxiliaryCurvePermutation_preserves_factor (V p hp) gaussianEllipticFactor g.1) ≫
    curveProductMap (C p hp) (C p hp) (matchingRotationMaps p hp d (fun i => (g.2 i).val))

omit [NumberField K] [NumberField.IsCMField K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ] in
@[reassoc] theorem gaussianCompactWordAction_projection (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (d : ∀ i, End (gaussianEllipticFactor i).toOver)
    (g : OrderedRotations) (i : Fin 5) :
    gaussianCompactWordAction p hp d g ≫ curveFactorProjection (C p hp) i =
      curveFactorProjection (C p hp) (auxiliaryCubePermutation g.1 i) ≫
      eqToHom (congrArg (fun X : Variety => X.toOver)
        (auxiliaryCurvePermutation_preserves_factor (V p hp) gaussianEllipticFactor g.1 i)) ≫
      matchingRotationMaps p hp d (fun j => (g.2 j).val) i := by
  unfold gaussianCompactWordAction
  rw [Category.assoc, curveProductMap_projection, ← Category.assoc,
    curveProductPermutation_projection, Category.assoc]

/-- The rational subspace detected by the normalized words is fixed by
every compact matching action. -/
theorem gaussianCompactWordAction_fixed_on_range (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (m : MarkedPeriod E)
    (B : CMKnownResults.CM.HodgeRealization (H m)) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (f : (V p hp).toOver ⟶ B.abelianVariety.toOver)
    (e : (E × E) ≃ₗ[K] (compactPeriodRationalPrimitiveProjector .gaussian p hp ζ hζ).range) (k : ℚ)
    (hPull : ∀ u, pullback f 1 (B.comparison u) = k • (e u).val)
    (q : ∀ i, (gaussianEllipticFactor i).toOver ⟶ R.abelianVariety.toOver)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver)
    (hRot : ∀ (i : Fin 2) (u : K), pullback (d i).asHom 1 (pullback (q i) 1 (R.comparison u)) =
      pullback (q i) 1 (R.comparison (primitiveDeckRoot .gaussian * u)))
    {S : Type} [AddCommGroup S] [Module ℚ S]
    (T : S →ₗ[ℚ] (P p hp).rationalCohomology 5)
    (hspan : (T.baseChange ℂ).range = Submodule.span ℂ (Set.range
      (pulledProjectedWord m B R (C p hp) (auxiliaryCurveMaps m B R (V p hp) gaussianEllipticFactor f q) τ)))
    (g : OrderedRotations) (x : S) :
    pullback (gaussianCompactWordAction p hp d g) 5 (T x) = T x := by
  let c := C p hp
  let π := curveProductPermutation c (auxiliaryCubePermutation g.1)
    (auxiliaryCurvePermutation_preserves_factor (V p hp) gaussianEllipticFactor g.1)
  let r := curveProductMap c c (matchingRotationMaps p hp d (fun i => (g.2 i).val))
  have hπ := fixed_on_rational_range T (pullback π 5) _ hspan
    (auxiliaryPulledProjectedWord_fixed_by_permutation m B R τ (V p hp) gaussianEllipticFactor f q g.1) x
  have hr := fixed_on_rational_range T (pullback r 5) _ hspan
    (pulledGaussianProjectedWord_fixed_by_matching_rotations p hp m B R τ f e k hPull q d hRot
      (fun i => (g.2 i).val)) x
  change pullback (π ≫ r) 5 (T x) = T x
  rw [← pullback_comp_eval, hr, hπ]

#print axioms gaussianCompactWordAction_fixed_on_range

end
end MumfordUpstream.GaussianAuxiliaryCurves
