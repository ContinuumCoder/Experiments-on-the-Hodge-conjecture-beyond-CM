import MumfordUpstream.RelativeSectionPoint
import MumfordUpstream.CubicRelativeAmbientIntegral

/-! The two marked sections miss the generic point of the relative affine chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial Set
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]

/-- No marked section contains the generic point of the integral affine chart. -/
theorem genericRelativeAffine_not_mem_section (p : Fin 5 → R) :
    cubicRelativeFiniteAffineEmbedding R (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Fin 5) R)) ∉
      range (cubicRelativeSection p) := by
  intro h
  obtain ⟨x,hx⟩ := h
  let v := cubicRelativeFiniteAffineEmbedding R
  let g := Spec.map (CommRingCat.ofHom (MvPolynomial.eval p))
  change (g ≫ v) x = v _ at hx
  rw [Scheme.Hom.comp_apply] at hx
  have h := v.isOpenEmbedding.injective hx
  have hI : RingHom.ker (MvPolynomial.eval p) ≤ (⊥ : Ideal (MvPolynomial (Fin 5) R)) := by
    intro t ht
    have ht₀ : t ∈ (g x).asIdeal := by
      change eval p t ∈ x.asIdeal
      have hz : eval p t = 0 := RingHom.mem_ker.mp ht
      rw [hz]
      exact Ideal.zero_mem _
    rw [h] at ht₀
    exact ht₀
  have hi : Function.Injective (MvPolynomial.eval p) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (le_bot_iff.mp hI)
  have hX : (X 0 : MvPolynomial (Fin 5) R) = C (p 0) := by
    apply hi
    rw [eval_X,eval_C]
  let s : Fin 5 → R := fun _ => p 0 + 1
  have hE := congrArg (MvPolynomial.eval s) hX
  rw [eval_X,eval_C] at hE
  have hE' : p 0 + 1 = p 0 + 0 := hE.trans (add_zero _).symm
  exact one_ne_zero (add_left_cancel hE')

/-- The common complement of the two sections is nonempty before any
specialization, so the relative projective embedding is available. -/
theorem cubicRelativeCorrectedModification_outside_nonempty
    (e : Fin 2 → RelativeNewtonCoordinates R ≃ₐ[R] RelativeNewtonCoordinates R) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    (((cubicRelativeCorrectedModification e p he D hD).outside : (cubicRelativeAmbient R).Opens) :
      Set (cubicRelativeAmbient R)).Nonempty := by
  rw [cubicRelativeCorrectedModification_outside_carrier]
  refine ⟨cubicRelativeFiniteAffineEmbedding R (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Fin 5) R)),?_⟩
  exact fun h => h.elim (genericRelativeAffine_not_mem_section (p 0)) (genericRelativeAffine_not_mem_section (p 1))

#print axioms cubicRelativeCorrectedModification_outside_nonempty

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
