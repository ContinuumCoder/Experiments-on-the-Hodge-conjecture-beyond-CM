import MumfordUpstream.AffineAnalyticLogSectionEvaluation
import MumfordUpstream.AffineAnalyticCartierNumeratorSections
import MumfordUpstream.HolomorphicPushforwardChartReadout

/-! In a fixed normal chart it suffices to compute the pointwise
normal contraction on algebraic log numerators. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.AffineNativeForms
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineComplexScheme A).left] [Smooth (affineComplexScheme A).hom]
  (g : A) (hg : IsRegular g) {ι : Type} [Fintype ι] [LinearOrder ι]
  (b : Basis ι A Ω[A⁄ℂ]) (j : ι) (hd : D ℂ A g = b j)
  {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom] (f : X ⟶ affineComplexScheme A)
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  [FiniteDimensional ℝ N] [FiniteDimensional ℂ N]

private abbrev Z := affineComplexScheme A
private abbrev T := schemeComplexPoints (Z A)
private abbrev H := StructureMorphism.analyticHolomorphicStructureSheaf (Z A)
private abbrev L (q : ℕ) := affineCartierLogModule A (q+1) g hg
private abbrev M (q : ℕ) := (StructureMorphism.algebraicModuleHolomorphicAnalytification (Z A)).obj (L A g hg q)
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev P := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
private abbrev Dₕ (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
local instance residueReadoutAffineIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (affineComplexScheme A).left)
local instance residueReadoutAffineSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (affineComplexScheme A).hom)
private abbrev num (q : ℕ) := affineAnalyticCartierNumerator A g (q+1) hg

variable (q : ℕ) (ρ : M A g hg q ⟶ (P A f).obj (Dₕ (X := X) q))
  (Q : OpenPartialHomeomorph (T A) (N × ℂ))
  (hQ : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Z A)) ∞ Q.symm Q.target)
  (Q' : OpenPartialHomeomorph (schemeComplexPoints X) N)
  (hQ' : ContMDiffOn 𝓘(ℂ,N) 𝓘(ℂ,E X) ∞ Q'.symm Q'.target)
  (y : schemeComplexPoints X) (hy : y ∈ Q'.source)
  (hx : schemeComplexPoints.map f y ∈ Q.source) (v : Fin q → N)

private abbrev x := schemeComplexPoints.map f y

private abbrev numReadout (V : Opens (T A)) (hV : x A f y ∈ V) :=
  holomorphicModuleChartReadout (num A g hg q) Q hQ V (x A f y) hV hx
    (Fin.cons ((0,1) : N × ℂ) (fun k => (v k,0)))

private abbrev resReadout (V : Opens (T A)) (hV : x A f y ∈ V) :=
  holomorphicPushforwardChartReadout f ρ Q' hQ' V y hV hy v

include hd in
theorem affineAnalyticResidueReadout_eq_of_units (S : Opens (T A))
    (hUnit : ∀ (V : Opens (T A)), V ≤ S → ∀ (hV : x A f y ∈ V) (w : (L A g hg q).val.obj (op ⊤)),
      numReadout A g hg f q Q hQ y hx v V hV (analyticUnitSectionOn (Z A) V w) =
        resReadout A g hg f q ρ Q' hQ' y hy v V hV (analyticUnitSectionOn (Z A) V w))
    (hS : x A f y ∈ S) (a : (M A g hg q).val.obj (op S)) :
    numReadout A g hg f q Q hQ y hx v S hS a =
      resReadout A g hg f q ρ Q' hQ' y hy v S hS a := by
  let x := schemeComplexPoints.map f y
  let ev (V : Opens (T A)) (hV : x ∈ V) (c : (H A).obj.obj (op V)) :=
    (show C^∞⟮𝓘(ℂ,E (Z A)), V; 𝓘(ℂ), ℂ⟯ from c) ⟨x,hV⟩
  let p (V : Opens (T A)) (_ : V ≤ S) (hV : x ∈ V) := numReadout A g hg f q Q hQ y hx v V hV
  let r (V : Opens (T A)) (_ : V ≤ S) (hV : x ∈ V) := resReadout A g hg f q ρ Q' hQ' y hy v V hV
  apply analyticPrincipalLogSectionEvaluation_eq_of_units A q g hg b j hd x S ev p r
  · intro V W k hW hV a
    exact holomorphicModuleChartReadout_restrict (num A g hg q) Q hQ k.le x hV hx _ a
  · intro V W k hW hV a
    exact holomorphicPushforwardChartReadout_restrict f ρ Q' hQ' k.le y hV hy v a
  · intro V _ hV c a
    exact holomorphicModuleChartReadout_smul (num A g hg q) Q hQ V x hV hx _ c a
  · intro V _ hV c a
    exact holomorphicPushforwardChartReadout_smul f ρ Q' hQ' V y hV hy v c a
  · exact hUnit

#print axioms affineAnalyticResidueReadout_eq_of_units

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
