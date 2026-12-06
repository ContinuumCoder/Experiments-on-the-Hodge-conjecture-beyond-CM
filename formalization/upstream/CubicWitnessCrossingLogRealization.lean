import MumfordUpstream.CubicWitnessExceptionalPointEquation
import MumfordUpstream.LogarithmicMixedSymbolRealization

/-! Realization of the actual Kähler logarithmic factors on the
punctured strict-transform Newton charts. -/

namespace MumfordUpstream.CubicAmbientTopology.NewtonCrossing

open MvPolynomial KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {y : Fin 5 → ℂ} {R : Type} [CommRing R] [Algebra ChartPolynomials R]
  (B : Finset ↥(vanishingCoordinates y)) (g : R)

/-- The actual localization of the Newton chart away from the strict
equation and the exceptional coordinates vanishing at the point. -/
abbrev crossingComplementRing := Localization.Away (g * pointBoundaryEquation R y B)

/-- The normal coordinate followed by the exceptional coordinates through
the point, in the actual coordinate ring of the chart. -/
def crossingCoordinate : Option ↥B → R
  | none => g
  | some j => algebraMap ChartPolynomials R (X j.val.val)

theorem crossingCoordinate_isUnit (i : Option ↥B) :
    IsUnit (algebraMap R (crossingComplementRing B g) (crossingCoordinate B g i)) := by
  have h := IsLocalization.Away.algebraMap_isUnit
    (S := crossingComplementRing B g) (g * pointBoundaryEquation R y B)
  rw [map_mul, IsUnit.mul_iff] at h
  cases i with
  | none => exact h.1
  | some j =>
    have hB := h.2
    change IsUnit (algebraMap R (crossingComplementRing B g)
      (∏ k ∈ B, algebraMap ChartPolynomials R (X k.val))) at hB
    rw [map_prod] at hB
    exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem
      (fun k : ↥(vanishingCoordinates y) =>
        algebraMap R (crossingComplementRing B g) (algebraMap ChartPolynomials R (X k.val)))
      j.property) hB

/-- The logarithmic factors are the units given by the actual
coordinate functions of the punctured chart. -/
def crossingUnit (i : Option ↥B) : (crossingComplementRing B g)ˣ :=
  (crossingCoordinate_isUnit B g i).unit

theorem crossingUnit_val (i : Option ↥B) :
    (crossingUnit B g i : crossingComplementRing B g) =
      algebraMap R (crossingComplementRing B g) (crossingCoordinate B g i) :=
  (crossingCoordinate_isUnit B g i).unit_spec

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [Algebra ℂ R]

local instance tangentNormedGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)

local instance tangentNormedSpace (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

/-- A mixed coordinate exterior word on an actual Newton chart
realizes by ordinary derivative covectors and the normal or exceptional
logarithmic covectors chosen in its exterior factors. -/
theorem smoothFormMap_crossingCoordinateWord
    (φ : crossingComplementRing B g →ₐ[ℂ] C(M,ℂ))
    (hφ : ∀ a : crossingComplementRing B g, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (n : ℕ) (I : Finset (Fin n)) (a : Fin n → crossingComplementRing B g)
    (i : Fin n → Option ↥B)
    (ha : ∀ j ∈ I, a j = algebraMap R (crossingComplementRing B g) (crossingCoordinate B g (i j)))
    (f : crossingComplementRing B g) (x : M) :
    Smooth.CochainMap.smoothFormMap φ hφ n
        ((Exterior.Forms.exteriorFormsEquiv (crossingComplementRing B g) n).symm
          (mixedKaehlerExteriorSymbol n I a (crossingUnit B g ∘ i) f)) x =
      AlternatingCovectors.Smooth.iteratedCovectorWedge n (φ f x) (fun j =>
        if j ∈ I then Algebra.SmoothManifoldForm.pullback (evaluatedUnit φ (crossingUnit B g (i j)))
          (evaluatedUnit_contMDiff φ hφ (crossingUnit B g (i j))) logarithmicNormalForm x
        else Smooth.SymbolPointwise.functionCovector φ hφ (a j) x) := by
  apply smoothFormMap_mixedKaehlerExteriorSymbol φ hφ n I a (crossingUnit B g ∘ i)
  intro j hj
  exact (ha j hj).trans (crossingUnit_val B g (i j)).symm

#print axioms crossingCoordinate_isUnit
#print axioms smoothFormMap_crossingCoordinateWord

end
end MumfordUpstream.CubicAmbientTopology.NewtonCrossing
