import MumfordUpstream.CubicNormalPivotDoublePoleBetti
import MumfordUpstream.RelativeClosedFormBoundary

/-! The exact boundary of the native compact double-pole class in
the actual supported de Rham cone. -/

namespace MumfordUpstream.CubicCompactPivotChart

open CategoryTheory Matrix MvPolynomial Set TopologicalSpace
open Mumford.Cubic
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicAmbientTopology (cubicAnalyticChartPolynomial)
open MumfordUpstream.LogarithmicMeridian MumfordUpstream.RelativeOpenDeRhamCone
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Kunneth
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

private abbrev V (p : Fin 5) := PivotIndex p → ℂ

private def coordinateComplement (p : Fin 5) (j : PivotIndex p) : Opens (V p) :=
  ⟨{y | y j ≠ 0}, isOpen_ne_fun (continuous_apply j) continuous_const⟩

private def normalEquation (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) :
    TopCat.of W ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun x => x.val j, (continuous_apply j).comp continuous_subtype_val⟩

private theorem normalEquation_nonzero (p : Fin 5) (j : PivotIndex p) (W : Opens (V p)) :
    MapsTo (normalEquation p j W) (pivotPuncturedOpen p j W : Set W) ({0}ᶜ : Set ℂ) :=
  fun _ hx => hx

/-- The actual compact cubic double pole represents the Thom cup
product of its tangential residue under the native de Rham cone comparison. -/
theorem exists_compactPivot_doublePole_coneResidue
    (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0)
    (hreg : ¬ ∀ i, eval (dehomogenizedLift p u) (pderiv i (cubicAnalyticChartPolynomial A b)) = 0)
    (N : MvPolynomial (PivotIndex p) ℂ) :
    let P := pivotPolynomial A b p
    let x := pivotCoordinates p u
    ∃ (j : PivotIndex p) (e : OpenPartialHomeomorph (V p) (V p)) (W : Opens (V p)),
      let O := coordinateComplement p j
      let U := pivotPuncturedOpen p j W
      let h := normalEquation p j W
      let hU := normalEquation_nonzero p j W
      ∃ (form : ManifoldDeRham.manifoldClosedForms (V p) U 5)
        (residue : ManifoldDeRham.manifoldClosedForms (V p) W 4),
      x ∈ e.source ∧ normalPivot P j x ∈ W ∧
      (∀ y ∈ W, eval (e.symm y) P = y j) ∧
      (∀ (y : U) (v : Fin 5 → TangentSpace 𝓘(ℝ,V p) y),
        form.val y v =
          (eval (e.symm y.val.val) N / (eval (e.symm y.val.val) P)^2) *
            (Matrix.of (fun k : PivotIndex p =>
              fderiv ℝ (e.symm : V p → V p) y.val.val
                (OpenEquivalence.openTangentEquiv y.val
                  (mfderiv 𝓘(ℝ,V p) 𝓘(ℝ,V p) (Subtype.val : U → W) y
                    (v (pivotCoordinateOrder p k)))))).det) ∧
      (deRhamConeConnectingComparisonIso W O 5).hom
        (deRhamConeBoundary W O 5
          (openDeRhamClassOfClosedForm (W ⊓ O) 5
            (ClosedPullback.manifoldClosedFormsPullback (unflattenComplement W O)
              (unflattenComplement_smooth W O) 5 form))) =
        RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup (R := ℂ)
          (TopCat.of W) (U : Set W) 2 4
          (rationalToComplexRelativeCohomology (TopCat.of W) (U : Set W) 2
            ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
              RelativeSequence.relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) h hU 2
                WindingResidue.Constructions.ExponentialCocycle.planeNormalClass))
          (smoothClosedFormBettiClass 4 residue) := by
  obtain ⟨j,e,W,form,residue,hx,hy,hEq,hForm,hBetti⟩ :=
    exists_compactPivot_doublePole_localBettiResidue A b p u hz hreg N
  exact ⟨j,e,W,form,residue,hx,hy,hEq,hForm,
    (closedFormConeBoundary_eq_relativeBetti W (coordinateComplement p j) 5 form).trans hBetti⟩

#print axioms exists_compactPivot_doublePole_coneResidue

end
end MumfordUpstream.CubicCompactPivotChart
