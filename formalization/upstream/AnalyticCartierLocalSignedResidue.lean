import MumfordUpstream.AffineNativeChartLogFraction
import MumfordUpstream.NativePrincipalDivisorNormalizedChart
import MumfordUpstream.AnalyticClosedResidueDifferentialTransport

/-! The signed derivative identity on an affine principal complement
descends to its actual smooth Cartier divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.AffineNativeForms MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] [Module.Free A Ω[A⁄ℂ]]
  (g : A) [IsDomain (hypersurfaceRing g)] [Algebra.Smooth ℂ (hypersurfaceRing g)] (hg : IsRegular g)

private abbrev Z := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev X := AffineComplexPoints.affineSchemeOver ℂ (hypersurfaceRing g)
private abbrev k := affinePrincipalDivisorMap A g
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X

local instance localSignedAmbientIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (Z A).left)
local instance localSignedAmbientSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (Z A).hom)
local instance localSignedDivisorIntegral : IsIntegral (affineOver (hypersurfaceRing g)).left :=
  inferInstanceAs (IsIntegral (X A g).left)
local instance localSignedDivisorSmooth : Smooth (affineOver (hypersurfaceRing g)).hom :=
  inferInstanceAs (Smooth (X A g).hom)

variable {U Y D : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral D.left] [Smooth D.hom]
  (j : U ⟶ Z A) [IsOpenImmersion j.left]
  (w : X A g ⟶ D) (f : Z A ⟶ Y) (i : D ⟶ Y)
  [IsOpenImmersion w.left] [IsOpenImmersion f.left] (h : IsPullback (k A g).left w.left f.left i.left)
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N] [FiniteDimensional ℝ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (Z A)) (N × ℂ))
  (hEq : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
  (hQ : ContMDiffOn 𝓘(ℂ,E (Z A)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Z A)) ω Q.symm Q.target)
  (hComp : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (schemeComplexPoints.map j))
  (hDim : Module.finrank ℂ N = genericDifferentialRank ℂ (hypersurfaceRing g))
  {ι : Type} [Fintype ι] [LinearOrder ι] (b : Basis ι A Ω[A⁄ℂ]) (a₀ : ι)
  (hNormal : KaehlerDifferential.D ℂ A g = b a₀)
  (hDisj : ∀ x, affineDivisorSchemeInclusion A g x ∉ j.left.opensRange)

private abbrev S := principalAmbientChartOpen A Q
private abbrev T := principalNormalChartOpen A Q
private abbrev V := (openImageFunctor f).obj (S A Q)
private abbrev K := preimageOpen i (V A f Q)
private abbrev d := normalizedPrincipalDivisorChart A g Q hEq hQ hQ' hDim
private abbrev F (q : ℕ) := analyticClosedChartFormPullback (k A g) w f i h (S A Q) q
private abbrev L (q : ℕ) := ((StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)).obj
  (affineCartierLogModule A q g hg)).val.obj (op (S A Q))
private abbrev nrm (q : ℕ) (N₀ : L A g hg Q (q+1)) :=
  nativeHolomorphicNormalResidue (T A Q) q (affineNativeNormalNumerator A g Q hQ hQ' (q+1) hg N₀)
private abbrev p (q : ℕ) := HolomorphicPullback.pullback
  (d A g Q hEq hQ hQ' hDim).symm (d A g Q hEq hQ hQ' hDim).symm.contMDiff q
private abbrev m (q : ℕ) :=
  (analyticCartierLogComplementMap j (affineDivisorSchemeInclusion A g) q
    (affineDivisorSchemeInclusion_invertible A g hg) hDisj).val.app (op (S A Q))

include hNormal hComp in
theorem analyticCartierLocalSignedResidue (q : ℕ)
    (a : L A g hg Q (q+1)) (a' : L A g hg Q (q+2))
    (r : DeRhamComplex.forms (E D) (K A f i Q) q)
    (r' : DeRhamComplex.forms (E D) (K A f i Q) (q+1))
    (hd : m A g hg j Q hDisj (q+2) a' =
      DeRhamComplex.differential (E U) (preimageOpen j (S A Q)) (q+1) (m A g hg j Q hDisj (q+1) a))
    (hr : p A g Q hEq hQ hQ' hDim q (F A g w f i h Q q r) = nrm A g hg Q hQ hQ' q a)
    (hr' : p A g Q hEq hQ hQ' hDim (q+1) (F A g w f i h Q (q+1) r') = nrm A g hg Q hQ hQ' (q+1) a') :
    r' = -DeRhamComplex.differential (E D) (K A f i Q) q r := by
  apply analyticClosedResidueDifferentialTransport (k A g) w f i h (S A Q)
    (normalZeroOpen (T A Q)) (d A g Q hEq hQ hQ' hDim) q r r'
  have hn := affineNativeChartLog_nativeResidue_signed A g j Q hQ hQ' hComp hEq hDim b a₀ q hg hNormal hDisj a a' hd
  exact hr'.trans (hn.trans (congrArg (fun t => -DeRhamComplex.differential N (normalZeroOpen (T A Q)) q t) hr.symm))

#print axioms analyticCartierLocalSignedResidue

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
