import MumfordUpstream.AnalyticCartierResiduePrincipalNumerator
import MumfordUpstream.AnalyticCartierResidueNormalContraction

/-! On a principal chart the ordinary analytic residue is the normal
contraction of the actual algebraic numerator. -/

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

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} (i : D ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X i ⟶ Y := Over.homMk i
local instance principalContractionStrictIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D)
local instance principalContractionStrictSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev E : Y.left.IdealSheafData := ⊤
private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification Y
private abbrev M := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)

variable (hI : Inv i.ker) (hT : Inv (i.ker * E)) (hD : Inv (E.comap i)) (q : ℕ)
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : Inv E) (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))
  (U : CartierCrossingSectionChart Y i E) (ht : U.c.t = 1)
  (V : Opens (schemeComplexPoints Y)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y U.U.1)

private abbrev W := preimageOpen (f i) V
private abbrev R := i ⁻¹ᵁ U.U.1
private abbrev hW := preimageOpen_le_analyticOpen Y (f i) U.U.1 V hV
private abbrev β := (cartierLogTargetIdealIso hI hT (Scheme.IdealSheafData.mul_top i.ker).symm (q+1)).hom
private abbrev ρ := M.map (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).g ≫
  (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA (Scheme.IdealSheafData.comap_top i)).hom

variable {B C : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C] [IsScalarTower ℝ ℂ C]
  (S : Opens B) (T : Opens C) (eY : S → V) (eX : T → W i V)
  (hY : ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,RegularSmoothness.NativeModel Y) ∞ eY)
  (hX : ContMDiff 𝓘(ℂ,C) 𝓘(ℂ,RegularSmoothness.NativeModel (X i)) ∞ eX)
  (j : T → S) (hj : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,B) ∞ j)

private abbrev φ := analyticChartOpenEvaluation Y U.U.1 V hV S eY hY
private abbrev hφ := analyticChartOpenEvaluation_smooth Y U.U.1 V hV S eY hY
private abbrev ψ := analyticChartOpenEvaluation (X i) (R i U) (W i V) (hW i U V hV) T eX hX
private abbrev F (q : ℕ) := SheafSections.holomorphicSheafSectionIso (RegularSmoothness.NativeModel (X i))
  (schemeComplexPoints (X i)) (W i V) q

include hj ht in
theorem analyticCartierOrdinaryResidue_principalNormalContraction
    (heval : ∀ a x, ψ i U V hV T eX hX (closedSectionAlgebraMap Y i U.U.1 a) x =
      φ i U V hV S eY hY a (j x))
    (x : T) (v : Fin q → TangentSpace 𝓘(ℝ,C) x) (n : TangentSpace 𝓘(ℝ,B) (j x))
    (hn : Smooth.SymbolPointwise.functionCovector (φ i U V hV S eY hY) (hφ i U V hV S eY hY)
      U.c.g (j x) (fun _ => n) = 1)
    (w : logNumeratorLattice (K := ℂ) (q+1) U.c.g) :
    let a := analyticUnitOnZariskiOpen Y U.U.1 V hV (U.principalChart.sections hI (q+1) w)
    let r := M.map (L.map (β i hI hT q)) ≫ ρ i hT hD q hB hE hA
    holomorphicFormPointEvaluation q x v
      (HolomorphicPullback.pullback eX hX q ((F i V q).inv (r.hom.app (op V) a))) =
      smoothExteriorAt (φ i U V hV S eY hY) (hφ i U V hV S eY hY) (q+1) (j x)
        (Fin.cons n (fun k => mfderiv 𝓘(ℝ,C) 𝓘(ℝ,B) j x (v k))) w.val := by
  intro a r
  let w' := U.principalNumeratorToUnitCrossing ht (q+1) w
  have h₀ := analyticUnitOnZariskiOpen_naturality Y (β i hI hT q) U.U.1 V hV
    (U.principalChart.sections hI (q+1) w)
  have h₁ := U.principalNumerator_section ht (q+1) hI hT w
  have hs : (L.map (β i hI hT q)).val.app (op V) a =
    analyticUnitOnZariskiOpen Y U.U.1 V hV (U.additional.total.sections hT (q+1) w') :=
    h₀.trans (congrArg (analyticUnitOnZariskiOpen Y U.U.1 V hV) h₁)
  have hu : closedSectionAlgebraMap Y i U.U.1 U.c.t = (1 : Γ((X i).left,R i U)) := by rw [ht,map_one]
  have h₂ := analyticCartierOrdinaryResidue_chartNormalContraction i U V hV S T eY eX hY hX j hj
    hT hD q hB hE hA (Scheme.IdealSheafData.comap_top i) heval
    (1 : Γ((X i).left,R i U)ˣ) hu x v n hn w'
  let a' := (L.map (β i hI hT q)).val.app (op V) a
  change holomorphicFormPointEvaluation q x v
    (HolomorphicPullback.pullback eX hX q ((F i V q).inv ((ρ i hT hD q hB hE hA).hom.app (op V) a'))) = _
  rw [show a' = _ from hs]
  dsimp only at h₂
  have hUnit : φ i U V hV S eY hY U.c.t (j x) = 1 := by rw [ht,map_one]; rfl
  let p := fun z => smoothExteriorAt (φ i U V hV S eY hY) (hφ i U V hV S eY hY) (q+1) (j x)
    (Fin.cons n (fun k => mfderiv 𝓘(ℝ,C) 𝓘(ℝ,B) j x (v k))) z
  let t := φ i U V hV S eY hY U.c.t (j x)
  have hEq : holomorphicFormPointEvaluation q x v
    (HolomorphicPullback.pullback eX hX q ((F i V q).inv
      ((ρ i hT hD q hB hE hA).hom.app (op V)
        (analyticUnitOnZariskiOpen Y U.U.1 V hV (U.additional.total.sections hT (q+1) w'))))) =
    t⁻¹ * p w'.val := h₂
  exact hEq.trans ((congrArg (fun z => z⁻¹ * p w'.val) hUnit).trans
    ((by rw [inv_one,one_mul] : (1 : ℂ)⁻¹ * p w'.val = p w'.val).trans
      (congrArg p (U.principalNumeratorToUnitCrossing_val ht (q+1) w))))

#print axioms analyticCartierOrdinaryResidue_principalNormalContraction

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
