import MumfordUpstream.CubicRelativeAmbient
import MumfordUpstream.CubicRelativeNewtonCenter
import MumfordUpstream.RelativeTwoSectionBlowup
import MumfordUpstream.CubicAmbientScrollPresentation

/-! The corrected finite-order centers glue on the actual compact ambient. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicFormsModel
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option maxRecDepth 7600

variable {R : Type} [CommRing R]

private abbrev P := RelativeNewtonCoordinates R

private theorem relativeNewtonOriginIdeal_eq_ker : relativeNewtonOriginIdeal R = RingHom.ker (eval (0 : Fin 5 → R)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [RingHom.mem_ker]
  · intro F hF
    have h0 : F.coeff 0 = 0 := by
      change constantCoeff F = 0
      simpa [RingHom.mem_ker,eval_zero] using hF
    rw [← pow_one (relativeNewtonOriginIdeal R)]
    apply (mem_pow_idealOfVars_iff' 1 F).mpr
    intro u hu
    rw [(Finsupp.degree_eq_zero_iff u).mp (Nat.lt_one_iff.mp hu)]
    exact h0

def relativeFramedCenter (e : P (R := R) ≃ₐ[R] P (R := R)) (D : Fin 4 → BranchPolynomial R) : Ideal (P (R := R)) :=
  (relativeAmpleMonomialIdeal R).comap
    ((quadraticSubstitution (relativeNewtonCorrectionVector D)).toRingHom.comp e.toRingHom)

theorem relativeFramedCenter_bounds [Nontrivial R] (e : P (R := R) ≃ₐ[R] P (R := R))
    (p : Fin 5 → R) (he : (eval 0).comp e.toRingHom = eval p)
    (D : Fin 4 → BranchPolynomial R) (hD : ∀ i, (D i).IsHomogeneous 2) :
    (RingHom.ker (eval p))^90 ≤ relativeFramedCenter e D ∧ relativeFramedCenter e D ≤ RingHom.ker (eval p) := by
  let I := relativeNewtonOriginIdeal R
  let T := quadraticSubstitution (relativeNewtonCorrectionVector D)
  let J := (relativeAmpleMonomialIdeal R).comap T.toRingHom
  have hI : I.comap e.toRingHom = RingHom.ker (eval p) := by
    change (relativeNewtonOriginIdeal R).comap e.toRingHom = RingHom.ker (eval p)
    rw [relativeNewtonOriginIdeal_eq_ker]
    ext x
    change eval 0 (e x) = 0 ↔ eval p x = 0
    rw [show eval 0 (e x) = eval p x from DFunLike.congr_fun he x]
  obtain ⟨hLo,hHi⟩ := tangentCenter_bounds I (relativeAmpleMonomialIdeal R) T.toRingHom
    (quadraticSubstitution_sub_mem _ (relativeNewtonCorrectionVector_quadratic D hD)) 90
    (relativeOriginIdeal_pow_le_ampleMonomialIdeal R) (relativeAmpleMonomialIdeal_le_origin R)
  change (RingHom.ker (eval p))^90 ≤ J.comap e.toRingHom ∧ J.comap e.toRingHom ≤ RingHom.ker (eval p)
  rw [← hI]
  refine ⟨?_,Ideal.comap_mono hHi⟩
  intro x hx
  apply hLo
  have hMap : (I.comap e.toRingHom).map e.toRingHom ≤ I := (Ideal.map_le_iff_le_comap).mpr le_rfl
  have hPow : ((I.comap e.toRingHom)^90).map e.toRingHom ≤ I^90 := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hMap 90
  exact hPow (Ideal.mem_map_of_mem e.toRingHom hx)

variable [Algebra ℂ R] [Nontrivial R]

instance cubicRelativeAmbientProjection_proper : IsProper (cubicRelativeAmbientProjection R) := by
  let : IsProper cubicAmbientToComplex := (Classical.choice CubicAmbientScroll.cubicAmbient_projectivePresentation).isProper
  exact inferInstanceAs (IsProper (pullback.snd cubicAmbientToComplex
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))))

/-- On the actual compact ambient the proper modification at the two
finite-order sections is the identity outside their images. -/
def cubicRelativeCorrectedModification
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    OpenModification (cubicRelativeAmbient R) := by
  refine relativeTwoSectionModification (cubicRelativeFiniteAffineEmbedding R) (cubicRelativeAmbientProjection R) (fun j => eval (p j))
    (fun j r => ⟨C r,eval_C r⟩) ?_ (fun j => relativeFramedCenter (e j) (D j)) 90 (by decide)
    (fun j => relativeFramedCenter_bounds (e j) (p j) (he j) (D j) (hD j))
  intro j
  change Spec.map (CommRingCat.ofHom (eval (p j))) ≫ cubicRelativeFiniteAffineEmbedding R ≫ cubicRelativeAmbientProjection R = 𝟙 _
  rw [cubicRelativeFiniteAffineEmbedding_over]
  change Spec.map (CommRingCat.ofHom (eval (p j))) ≫ Spec.map (CommRingCat.ofHom (C : R →+* P (R := R))) = 𝟙 _
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : (eval (p j)).comp (C : R →+* P (R := R)) = RingHom.id R := RingHom.ext eval_C
  rw [h,show CommRingCat.ofHom (RingHom.id R) = 𝟙 (CommRingCat.of R) from rfl,Spec.map_id]

theorem cubicRelativeCorrectedModification_proper [IsNoetherianRing R]
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    IsProper (cubicRelativeCorrectedModification e p he D hD).toBase := by
  unfold cubicRelativeCorrectedModification
  apply relativeTwoSectionModification_proper

theorem cubicRelativeCorrectedModification_overBase_proper [IsNoetherianRing R]
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    IsProper ((cubicRelativeCorrectedModification e p he D hD).toBase ≫ cubicRelativeAmbientProjection R) := by
  let : IsProper (cubicRelativeCorrectedModification e p he D hD).toBase :=
    cubicRelativeCorrectedModification_proper e p he D hD
  infer_instance

#print axioms relativeFramedCenter_bounds
#print axioms cubicRelativeCorrectedModification
#print axioms cubicRelativeCorrectedModification_proper
#print axioms cubicRelativeCorrectedModification_overBase_proper

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
