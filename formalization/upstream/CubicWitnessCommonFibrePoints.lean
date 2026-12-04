import MumfordUpstream.CubicWitnessCommonModification

/-! Actual complex points above a singularity lift to the common
pointed étale scheme, with normalized coordinate equal to the origin. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

private theorem specMap_comp_of_ringHom {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (p : S →+* T) (f : R →+* S) (g : R →+* T) (h : p.comp f = g) :
    Spec.map (CommRingCat.ofHom p) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom g) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

private theorem liftSpecPoint_alongComparison {R B : Type} [CommRing R] [CommRing B]
    {X Z W Y : Scheme.{0}} (m : X ⟶ Z) (a : Y ⟶ X) (b : Y ⟶ W)
    (i : Spec (.of R) ⟶ Z) (n : W ⟶ Spec (.of R))
    (π : Y ⟶ Spec (.of B)) (f g : R →+* B)
    (H : IsPullback a π m (Spec.map (CommRingCat.ofHom g) ≫ i))
    (Hb : b ≫ n = π ≫ Spec.map (CommRingCat.ofHom f))
    (p : B →+* ℂ) (r s : R →+* ℂ) (hp₀ : p.comp f = r) (hp₁ : p.comp g = s)
    (z : Spec (.of ℂ) ⟶ X) (hz : z ≫ m = Spec.map (CommRingCat.ofHom s) ≫ i) :
    ∃ w : Spec (.of ℂ) ⟶ Y, w ≫ a = z ∧ w ≫ π = Spec.map (CommRingCat.ofHom p) ∧
      w ≫ b ≫ n = Spec.map (CommRingCat.ofHom r) := by
  let p' := Spec.map (CommRingCat.ofHom p)
  have hpG := specMap_comp_of_ringHom p g s hp₁
  have hpF := specMap_comp_of_ringHom p f r hp₀
  have h : z ≫ m = p' ≫ (Spec.map (CommRingCat.ofHom g) ≫ i) :=
    hz.trans ((congrArg (· ≫ i) hpG.symm).trans (Category.assoc _ _ _))
  let w := H.lift z p' h
  have hw : w ≫ π = p' := H.lift_snd _ _ _
  refine ⟨w, H.lift_fst _ _ _, hw, ?_⟩
  rw [Hb, ← Category.assoc, hw]
  exact hpF

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD

theorem witnessCommonNewton_liftComplexFibre
    (j : Fin 2) (d : NewtonAmbientRing) {Y : Scheme.{0}}
    (a : Y ⟶ (M h₀ h₁ hA hdet D hD).globalModel)
    (b : Y ⟶ witnessNewtonScheme)
    (π : Y ⟶ Spec (.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d)))
    (H : IsPullback a π (M h₀ h₁ hA hdet D hD).toBase
      (Spec.map (CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)) ≫ witnessFiniteAffineEmbedding))
    (Hb : b ≫ witnessNewtonToAmbient =
      π ≫ Spec.map (CommRingCat.ofHom (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d)))
    (p : WitnessCommonCenterRing h₀ h₁ hA hdet D j d →+* ℂ)
    (hp₀ : p.comp (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d) = eval (0 : Fin 5 → ℂ))
    (hp₁ : p.comp (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d) =
      eval (actualFramedCenter (witnessRows ℂ) 8 j))
    (z : Spec (.of ℂ) ⟶ (M h₀ h₁ hA hdet D hD).globalModel)
    (hz : z ≫ (M h₀ h₁ hA hdet D hD).toBase =
      Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) ≫ witnessFiniteAffineEmbedding) :
    ∃ w : Spec (.of ℂ) ⟶ Y, w ≫ a = z ∧ w ≫ π = Spec.map (CommRingCat.ofHom p) ∧
      w ≫ b ≫ witnessNewtonToAmbient = Spec.map (CommRingCat.ofHom (eval (0 : Fin 5 → ℂ))) :=
  liftSpecPoint_alongComparison (R := NewtonAmbientRing)
    (B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d) (M h₀ h₁ hA hdet D hD).toBase
    a b witnessFiniteAffineEmbedding witnessNewtonToAmbient π _ _ H Hb p _ _ hp₀ hp₁ z hz

#print axioms witnessCommonNewton_liftComplexFibre

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
