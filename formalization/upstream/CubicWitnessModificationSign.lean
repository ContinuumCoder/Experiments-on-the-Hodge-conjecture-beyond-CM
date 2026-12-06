import MumfordUpstream.CubicWitnessAffineSign
import MumfordUpstream.CubicWitnessGlobalCenterAffine
import MumfordUpstream.CubicWitnessProperModification
import MumfordUpstream.OpenModificationInvolution
import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.Functor

/-! The scheme involution of the actual compact ambient lifts to the
proper modification at the two thickened witness centers. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicAlgebraicAmbient
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups
open Blowup.Functor.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev J := witnessAffineCenterUnion h₀ h₁ hA hdet D
private abbrev f := (deckPolynomial 4).toRingHom
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD

private theorem centerUnion_map : (J h₀ h₁ hA hdet D).map f = J h₀ h₁ hA hdet D := by
  have h : (J h₀ h₁ hA hdet D).comap f = J h₀ h₁ hA hdet D := by
    change (witnessAffineCenter h₀ h₁ hA hdet 0 (D 0) ⊓
      witnessAffineCenter h₀ h₁ hA hdet 1 (D 1)).comap f =
        witnessAffineCenter h₀ h₁ hA hdet 0 (D 0) ⊓ witnessAffineCenter h₀ h₁ hA hdet 1 (D 1)
    rw [Ideal.comap_inf, witnessAffineCenter_comap_deck, witnessAffineCenter_comap_deck]
  have hm := Ideal.map_comap_of_surjective f (deckPolynomial_involutive 4).surjective (J h₀ h₁ hA hdet D)
  rw [h] at hm
  exact hm

private def localModelSign : (M h₀ h₁ hA hdet D hD).localModel ⟶ (M h₀ h₁ hA hdet D hD).localModel :=
  affineBlowupMapTo (J h₀ h₁ hA hdet D) (J h₀ h₁ hA hdet D) f
    (centerUnion_map h₀ h₁ hA hdet D)

private theorem localModelSign_sq :
    localModelSign h₀ h₁ hA hdet D hD ≫ localModelSign h₀ h₁ hA hdet D hD = 𝟙 _ := by
  let I := J h₀ h₁ hA hdet D
  have h : I.map f = I := centerUnion_map h₀ h₁ hA hdet D
  have hf : f.comp f = RingHom.id _ := RingHom.ext (deckPolynomial_involutive 4)
  have hm : I.map (f.comp f) = I := hf.symm ▸ Ideal.map_id I
  have he := affineBlowupMapTo_comp I I I f f h h hm
  have hI : affineBlowupMapTo I I (f.comp f) hm = 𝟙 _ := by simp only [hf, affineBlowupMapTo_id]
  exact he.symm.trans hI

private theorem localModelSign_over :
    localModelSign h₀ h₁ hA hdet D hD ≫ (M h₀ h₁ hA hdet D hD).localMap =
      (M h₀ h₁ hA hdet D hD).localMap ≫ witnessFiniteAffineSign :=
  affineBlowupMapTo_over _ _ _ _

private theorem deckCoordinate_center (j : Fin 2) :
    deckCoordinate 4 (actualFramedCenter (witnessRows ℂ) 8 j) =
      actualFramedCenter (witnessRows ℂ) 8 j := by
  have h : actualFramedCenter (witnessRows ℂ) 8 j 4 = 0 := by fin_cases j <;> rfl
  funext i
  by_cases hi : i = 4
  · subst i
    simp [deckCoordinate, h]
  · simp [deckCoordinate, hi]

private theorem witnessFiniteAffineSign_center (j : Fin 2) :
    witnessFiniteAffineSign (witnessFinitePoint j) = witnessFinitePoint j := by
  apply PrimeSpectrum.ext
  ext p : 1
  change MvPolynomial.eval (actualFramedCenter (witnessRows ℂ) 8 j) (deckPolynomial 4 p) = 0 ↔
    MvPolynomial.eval (actualFramedCenter (witnessRows ℂ) 8 j) p = 0
  rw [eval_deckPolynomial, deckCoordinate_center]

private theorem cubicAmbientSign_center (j : Fin 2) :
    cubicAmbientSign (witnessFiniteAffineEmbedding (witnessFinitePoint j)) =
      witnessFiniteAffineEmbedding (witnessFinitePoint j) := by
  have h := congrArg (fun f : Spec (.of NewtonAmbientRing) ⟶ cubicAmbientScheme =>
    f (witnessFinitePoint j)) witnessFiniteAffineSign_embedding
  change witnessFiniteAffineEmbedding (witnessFiniteAffineSign (witnessFinitePoint j)) = _ at h
  rw [witnessFiniteAffineSign_center] at h
  exact h.symm

theorem cubicAmbientSign_outside {x : cubicAmbientScheme} (hx : x ∈ witnessModelOutside) :
    cubicAmbientSign x ∈ witnessModelOutside := by
  rintro ⟨j, hj⟩
  apply hx
  refine ⟨j, ?_⟩
  have h : cubicAmbientSign (cubicAmbientSign x) = x :=
    congrArg (fun f => f x) cubicAmbientSign_sq
  exact (cubicAmbientSign_center j).symm.trans ((congrArg cubicAmbientSign hj).trans h)

def witnessCompactModificationInvolution : (M h₀ h₁ hA hdet D hD).Involution where
  base := cubicAmbientSign
  chart := witnessFiniteAffineSign
  localModel := localModelSign h₀ h₁ hA hdet D hD
  base_sq := cubicAmbientSign_sq
  chart_sq := witnessFiniteAffineSign_sq
  localModel_sq := localModelSign_sq h₀ h₁ hA hdet D hD
  chart_over := witnessFiniteAffineSign_embedding
  localModel_over := localModelSign_over h₀ h₁ hA hdet D hD
  outside := fun _ hx => cubicAmbientSign_outside hx

#print axioms witnessCompactModificationInvolution

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
