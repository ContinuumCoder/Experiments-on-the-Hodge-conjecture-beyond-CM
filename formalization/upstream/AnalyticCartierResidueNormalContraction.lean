import MumfordUpstream.AnalyticCartierResidueGeneratorReadout
import MumfordUpstream.ClosedOrdinaryResiduePointReadout
import MumfordUpstream.AffineClosedAnalyticResidue

/-! In a transverse analytic chart the actual additive Cartier
residue is the normal contraction of the algebraic log numerator. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]
  {E : Y.left.IdealSheafData}

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i
local instance contractionStrictIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance contractionStrictSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)

variable (Z : CartierCrossingSectionChart Y i E)
  (V : Opens (schemeComplexPoints Y))
  (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y Z.U.1)

private abbrev W := preimageOpen (f i) V
private abbrev A := i ⁻¹ᵁ Z.U.1
private abbrev hW := preimageOpen_le_analyticOpen Y (f i) Z.U.1 V hV

variable {B C : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C] [IsScalarTower ℝ ℂ C]
  (S : Opens B) (T : Opens C)
  (eY : S → V) (eX : T → W i V)
  (hY : ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,RegularSmoothness.NativeModel Y) ∞ eY)
  (hX : ContMDiff 𝓘(ℂ,C) 𝓘(ℂ,RegularSmoothness.NativeModel (X i)) ∞ eX)
  (j : T → S) (hj : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ j)

private abbrev φ := analyticChartOpenEvaluation Y Z.U.1 V hV S eY hY
private abbrev hφ := analyticChartOpenEvaluation_smooth Y Z.U.1 V hV S eY hY
private abbrev ψ := analyticChartOpenEvaluation (X i) (A i Z) (W i V) (hW i Z V hV) T eX hX
private abbrev hψ := analyticChartOpenEvaluation_smooth (X i) (A i Z) (W i V) (hW i Z V hV) T eX hX
private abbrev F (q : ℕ) := SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel (X i))
  (schemeComplexPoints (X i)) (W i V) q

private theorem evaluateUnitInverse {R : Type*} [CommRing R] [Algebra ℂ R]
    {U : Type*} [TopologicalSpace U] (p : R →ₐ[ℂ] C(U,ℂ)) (u : Rˣ) (x : U) :
    p (↑u⁻¹ : R) x = (p (u : R) x)⁻¹ := by
  let g : R →+* ℂ :=
    { toFun := fun a => p a x
      map_one' := by simp
      map_mul' := by intro a b; simp
      map_zero' := by simp
      map_add' := by intro a b; simp }
  exact Units.val_inv_eq_inv_val (Units.map g.toMonoidHom u)

variable (hT : Inv (i.ker * E)) (hD : Inv (E.comap i)) (q : ℕ)
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : Inv E) (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
  (hb : E.comap i = ⊤)

private abbrev r := closedSectionAlgebraMap Y i Z.U.1
private abbrev u_eq (u : Γ((X i).left,A i Z)ˣ) := r i Z Z.c.t = (u : Γ((X i).left,A i Z))

include hj in
theorem analyticCartierOrdinaryResidue_chartNormalContraction
    (heval : ∀ a x, ψ i Z V hV T eX hX (r i Z a) x = φ i Z V hV S eY hY a (j x))
    (u : Γ((X i).left,A i Z)ˣ) (hu : u_eq i Z u)
    (x : T) (v : Fin q → TangentSpace 𝓘(ℝ,C) x) (n : TangentSpace 𝓘(ℝ,B) (j x))
    (hn : Smooth.SymbolPointwise.functionCovector (φ i Z V hV S eY hY) (hφ i Z V hV S eY hY)
      Z.c.g (j x) (fun _ => n) = 1)
    (w : logNumeratorLattice (K := ℂ) (q+1) (Z.c.g*Z.c.t)) :
    let a := analyticUnitOnZariskiOpen Y Z.U.1 V hV (Z.additional.total.sections hT (q+1) w)
    let ρ := M.map (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).g ≫
        (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA hb).hom
    holomorphicFormPointEvaluation q x v
      (HolomorphicPullback.pullback eX hX q ((F i V q).inv (ρ.hom.app (op V) a))) =
    (φ i Z V hV S eY hY Z.c.t (j x))⁻¹ *
      smoothExteriorAt (φ i Z V hV S eY hY) (hφ i Z V hV S eY hY) (q+1) (j x)
        (Fin.cons n (fun k => mfderiv 𝓘(ℝ,C) 𝓘(ℝ,B) j x (v k))) w.val := by
  dsimp only
  rw [analyticCartierOrdinaryResidue_apply_chartNumerator i hT hD q hB hE hA hb Z V hV u hu w]
  rw [closedOrdinaryUnitReadout_chart_point]
  let Φ := φ i Z V hV S eY hY
  let Ψ := ψ i Z V hV T eX hX
  let a := affineClosedResidueNumerator Y i Z.U Z.c Z.g_conormal q w
  rw [smoothExteriorAt_smul, evaluateUnitInverse Ψ u x]
  let e := closedCartierSectionEquiv Y i Z.U Z.c.g Z.g_conormal
  have ht : e Z.c.tStrict = (u : Γ((X i).left,A i Z)) :=
    (closedCartierSectionEquiv_mk Y i Z.U Z.c.g Z.g_conormal Z.c.t).trans hu
  rw [← ht]
  exact affineClosedResidue_normalizedChart Y i Z.U Z.c Z.g_conormal
    Φ (hφ i Z V hV S eY hY) Ψ (hψ i Z V hV T eX hX) j hj heval q x v n hn w

#print axioms analyticCartierOrdinaryResidue_chartNormalContraction

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
