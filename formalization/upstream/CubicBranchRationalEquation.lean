import Mumford.PolynomialQuotientRing
import Mumford.CubicFrameCoefficientMaps
import MumfordUpstream.CubicBranchCertifiedZariski

/-! The corrected compact cubic equation over the ring of rational
parameter functions, with its literal fibre specializations. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private theorem map_correctedEquation {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (D : Fin 4 → BranchPolynomial R) (P : BranchPolynomial R) :
    MvPolynomial.map g (X .z ^ 2 + rename branchToNewton (branchCorrection D P)) =
      X .z ^ 2 + rename branchToNewton (branchCorrection (fun i => (D i).map g) (P.map g)) := by
  let T := MvPolynomial.map (σ := NewtonVariable) g
  let z : MvPolynomial NewtonVariable R := X .z
  let Q : MvPolynomial NewtonVariable R := rename branchToNewton (branchCorrection D P)
  have hz : T z = X .z := MvPolynomial.map_X g _
  have hLeft : T (z ^ 2) = X .z ^ 2 :=
    (T.map_pow z 2).trans (congrArg (fun x : MvPolynomial NewtonVariable S => x ^ 2) hz)
  have hRight : T Q = rename branchToNewton
      (branchCorrection (fun i => (D i).map g) (P.map g)) :=
    (MvPolynomial.map_rename g branchToNewton (branchCorrection D P)).trans
      (congrArg (fun q : BranchPolynomial S => rename branchToNewton q) (branchCorrection_map g D P))
  exact (T.map_add (z ^ 2) Q).trans
    (congrArg₂ (fun x y : MvPolynomial NewtonVariable S => x + y) hLeft hRight)

private theorem exists_correctedEquation_of_specialization {R S : Type*} [CommRing R]
    (D : Fin 4 → BranchPolynomial R) (P : BranchPolynomial R) (g : S → R →+* ℂ)
    (B : S → BranchPolynomial ℂ) (hB : ∀ s, P.map (g s) = B s) :
    ∃ E : MvPolynomial NewtonVariable R, ∀ s,
      E.map (g s) = X .z ^ 2 + rename branchToNewton
        (branchCorrection (fun i => (D i).map (g s)) (B s)) := by
  refine ⟨X .z ^ 2 + rename branchToNewton (branchCorrection D P), fun s => ?_⟩
  rw [map_correctedEquation, hB s]

theorem branchFamily_correctedEquation_over_quotients
    {S : Type*} (a : S → CubicBranchParameter)
    (hDist : ∀ s, Function.Injective (a s).points)
    (h₀ : ∀ s, (a s).rows.entries 0 2 ≠ 0)
    (h₁ : ∀ s, (a s).rows.entries 1 2 ≠ 0)
    (hA : ∀ s, (coefficients (a s).rows (a s).gamma).a5Base ≠ 0)
    (hdet : ∀ s, sectionChartEvaluation (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s)
      sectionFrameDeterminant ≠ 0)
    (j : Fin 2) (D : Fin 4 → BranchPolynomial (polynomialQuotientRing a)) :
    ∃ E : MvPolynomial NewtonVariable (polynomialQuotientRing a), ∀ s,
      E.map (quotientEvaluation a s) = X .z ^ 2 + rename branchToNewton
        (branchCorrection (fun i => (D i).map (quotientEvaluation a s))
          (actualFramedBranchEquation (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s) j)) := by
  let u (s : S) := framedConfigurationPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s)
  let e := liftQuotientEvaluation a u
    (framedConfigurationPoint_isPolynomialQuotient a hDist h₀ h₁ hA hdet)
  let P : BranchPolynomial FrameChart := equationInFrame framedCoefficients (framedCentre j) (framedAxis j)
  let B (s : S) : BranchPolynomial ℂ :=
    actualFramedBranchEquation (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s) j
  have hP (s : S) : (P.map e).map (quotientEvaluation a s) = B s := by
    have he : (quotientEvaluation a s).comp e = u s := by
      ext b
      rfl
    have hv : (fun i => u s ∘ framedAxis j i) =
        actualFramedAxis (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s) j :=
      funext (framedAxis_atPoint _ _ _ _ _ _ j)
    rw [MvPolynomial.map_map, he]
    dsimp only [P]
    rw [equationInFrame_map, framedConfigurationPoint_coefficients _ _ _ _ _ _,
      framedCentre_atPoint _ _ _ _ _ _, hv]
    rfl
  exact exists_correctedEquation_of_specialization D (P.map e) (quotientEvaluation a) B hP

#print axioms branchFamily_correctedEquation_over_quotients

end
end MumfordUpstream.CubicAmbientTopology

