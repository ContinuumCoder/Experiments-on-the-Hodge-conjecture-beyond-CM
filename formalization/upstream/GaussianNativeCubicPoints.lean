import MumfordUpstream.GaussianCubicChartInverse
import MumfordUpstream.GaussianCharacterCoordinates

/-! The actual affine coordinate maps identify the marked cubic points
over the common square-root parameter. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open Polynomial Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open Mumford.GaussianCubicInfinityChart MumfordUpstream.GaussianWeierstrassScheme

noncomputable section

set_option maxHeartbeats 390000

variable (p : IncidenceIndex → ℂ)

/-- Closed points in the stated open of the cubic have actual
characters lifting to the square-root chart. -/
theorem exists_gaussianCharacter_of_markedCubic (hp : Function.Injective p)
    (h₀ : (branchPlaneRows p).entries 0 2 ≠ 0) (h₁ : (branchPlaneRows p).entries 1 2 ≠ 0)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)
    (u k b f s z : ℂ) (hu : u ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1)
    (he : infinityEquation (coefficients (branchPlaneRows p) (u ^ 4)) k 1 b f s z = 0)
    (hmarks : ∀ j, (Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
      (infinityIncidence (branchPlaneRows p) k b f s)).eval (p j) ≠ 0)
    (hleading : (Lagrange.interpolate Finset.univ (p ∘ Sum.inl)
      (infinityIncidence (branchPlaneRows p) k b f s)).coeff 3 ≠ 0) :
    ∃ χ : rootChar p, chosenRoot p χ = u ∧
      (fun j => χ (affineCubicCoordinates p j)) = ![k, b, f, s, z, u ^ 4] := by
  obtain ⟨w, hw, hws, hwk, hwb, hwf, hwz⟩ :=
    exists_cubicCoordinates_preimage hp h₀ h₁ hdet u k b f s z hu hs hs₁ he hmarks hleading
  obtain ⟨η, hη⟩ := characterPoint_surjective p w
  have h := character_originalParameterValue p η
  rw [hη, hw] at h
  let χ := liftSquareRootCharacter p η u h
  have hr : chosenRoot p χ = u := liftSquareRootCharacter_root p η u h
  have hχ : originalChar p χ = η := liftSquareRootCharacter_restrict p η u h
  refine ⟨χ, hr, ?_⟩
  have hf := eval_affineCubicCoordinates p χ
  dsimp only at hf
  rw [hχ, hη, hw, hws, hwk, hwb, hwf, hr, hwz, ← pow_mul] at hf
  norm_num at hf
  exact hf

/-- On the common root parameter, the actual regular coordinates
distinguish all characters of the Gaussian chart. -/
theorem gaussianCharacter_injective_at_root (hp : Function.Injective p)
    (hdet : determinantRatio (branchPlaneRows p) ≠ 0)
    (χ η : rootChar p) (hr : chosenRoot p χ = chosenRoot p η)
    (hc : (fun j => χ (affineCubicCoordinates p j)) = (fun j => η (affineCubicCoordinates p j))) :
    χ = η := by
  let w := characterPoint p (originalChar p χ)
  let w' := characterPoint p (originalChar p η)
  have hx := eval_affineCubicCoordinates p χ
  have hy := eval_affineCubicCoordinates p η
  dsimp only at hx hy
  have hf := hx.symm.trans (hc.trans hy)
  have hs : w.val.s = w'.val.s := congrFun hf (3 : Fin 6)
  have hk : cubicBaseCoordinate w = cubicBaseCoordinate w' := congrFun hf (0 : Fin 6)
  have hb : cubicLinearCoordinate w = cubicLinearCoordinate w' := congrFun hf (1 : Fin 6)
  have hF : cubicFibreCoordinate w = cubicFibreCoordinate w' := congrFun hf (2 : Fin 6)
  have hZ : cubicCoveringCoordinate w (chosenRoot p χ) = cubicCoveringCoordinate w' (chosenRoot p χ) :=
    (congrFun hf (4 : Fin 6)).trans (congrArg (cubicCoveringCoordinate w') hr.symm)
  have hu : (chosenRoot p χ) ^ 2 = originalParameterValue w' :=
    (congrArg (· ^ 2) hr).trans (chosenRoot_sq p η)
  have hw := cubicCoordinates_injective_over_root hp hdet (chosenRoot p χ)
    (chosenRoot_sq p χ) hu hs hk hb hF hZ
  have hChar := characterPoint_injective p hw
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · exact congrArg AlgHom.toRingHom hChar
  · exact hr

#print axioms exists_gaussianCharacter_of_markedCubic
#print axioms gaussianCharacter_injective_at_root

end

end MumfordUpstream.GaussianCompactCubicChart
