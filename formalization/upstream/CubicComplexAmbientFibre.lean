import MumfordUpstream.CubicRelativeAmbient
import MumfordUpstream.OpenModificationFibre

/-! The fibre of the relative ambient is the original complex ambient, with its exact finite chart and sections. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {R : Type} [CommRing R] [Algebra ℂ R]

private abbrev pointSpec (f : R →ₐ[ℂ] ℂ) := Spec.map (CommRingCat.ofHom f.toRingHom)
private abbrev polSpec (f : R →ₐ[ℂ] ℂ) := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 5) f.toRingHom))
private abbrev baseSpec (R : Type) [CommRing R] [Algebra ℂ R] := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

theorem relativePointSpec_base (f : R →ₐ[ℂ] ℂ) : pointSpec f ≫ baseSpec R = 𝟙 _ := by
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : f.toRingHom.comp (algebraMap ℂ R) = RingHom.id ℂ := RingHom.ext f.commutes
  rw [h]
  exact Spec.map_id (CommRingCat.of ℂ)

def cubicComplexAmbientFibre (f : R →ₐ[ℂ] ℂ) : cubicAmbientScheme ⟶ cubicRelativeAmbient R :=
  pullback.lift (𝟙 _) (cubicAmbientToComplex ≫ pointSpec f) (by rw [Category.id_comp,Category.assoc,relativePointSpec_base,Category.comp_id])

theorem cubicComplexAmbientFibre_isPullback (f : R →ₐ[ℂ] ℂ) :
    IsPullback (cubicComplexAmbientFibre f) cubicAmbientToComplex (cubicRelativeAmbientProjection R) (pointSpec f) := by
  have h : IsPullback (𝟙 cubicAmbientScheme) cubicAmbientToComplex cubicAmbientToComplex (pointSpec f ≫ baseSpec R) := by
    rw [relativePointSpec_base]
    exact IsPullback.of_horiz_isIso (by simp)
  have h₀ : cubicComplexAmbientFibre f ≫ pullback.fst cubicAmbientToComplex (baseSpec R) = 𝟙 _ := pullback.lift_fst _ _ _
  have h₁ : cubicComplexAmbientFibre f ≫ cubicRelativeAmbientProjection R = cubicAmbientToComplex ≫ pointSpec f :=
    pullback.lift_snd _ _ _
  rw [← h₀] at h
  exact h.of_right h₁ (IsPullback.of_hasPullback cubicAmbientToComplex (baseSpec R))

theorem cubicComplexAmbientFibre_affine (f : R →ₐ[ℂ] ℂ) :
    polSpec f ≫ cubicRelativeFiniteAffineEmbedding R = witnessFiniteAffineEmbedding ≫ cubicComplexAmbientFibre f := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [ (cubicRelativeFiniteAffineEmbedding_isPullback R).w.symm ]
    simp only [cubicComplexAmbientFibre,pullback.lift_fst,Category.comp_id,← Category.assoc,← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have h : (MvPolynomial.map (σ := Fin 5) f.toRingHom).comp (MvPolynomial.map (algebraMap ℂ R)) = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply,MvPolynomial.map_C,RingHom.id_apply]
        exact congrArg (C : ℂ →+* MvPolynomial (Fin 5) ℂ) (f.commutes c)
      · intro i
        simp only [RingHom.comp_apply,MvPolynomial.map_X,RingHom.id_apply]
    rw [h]
    change (Spec.map (𝟙 _) ≫ witnessFiniteAffineEmbedding) = _
    rw [Spec.map_id,Category.id_comp]
  · simp only [Category.assoc]
    change (polSpec f ≫ (cubicRelativeFiniteAffineEmbedding R ≫ cubicRelativeAmbientProjection R)) =
      witnessFiniteAffineEmbedding ≫ (cubicComplexAmbientFibre f ≫ pullback.snd _ _)
    rw [cubicRelativeFiniteAffineEmbedding_over,cubicComplexAmbientFibre,pullback.lift_snd,
      ← Category.assoc,witnessFiniteAffineEmbedding_structure]
    exact (affinePolynomialCoefficient_isPullback (Fin 5) f.toRingHom).w

omit [Algebra ℂ R] in
theorem relativeEvaluation_map {S : Type} [CommRing S] (f : R →+* S) (p : Fin 5 → R) :
    (eval (f ∘ p)).comp (MvPolynomial.map f) = f.comp (eval p) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,MvPolynomial.map_C,eval_C]
  · intro i
    simp only [RingHom.comp_apply,MvPolynomial.map_X,eval_X,Function.comp_apply]

def cubicComplexSection (p : Fin 5 → ℂ) : Spec (CommRingCat.of ℂ) ⟶ cubicAmbientScheme :=
  Spec.map (CommRingCat.ofHom (eval p)) ≫ witnessFiniteAffineEmbedding

def cubicRelativeSection (p : Fin 5 → R) : Spec (CommRingCat.of R) ⟶ cubicRelativeAmbient R :=
  Spec.map (CommRingCat.ofHom (eval p)) ≫ cubicRelativeFiniteAffineEmbedding R

theorem cubicRelativeSection_over (p : Fin 5 → R) : cubicRelativeSection p ≫ cubicRelativeAmbientProjection R = 𝟙 _ := by
  unfold cubicRelativeSection
  rw [Category.assoc,cubicRelativeFiniteAffineEmbedding_over,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : (eval p).comp C = RingHom.id R := RingHom.ext eval_C
  rw [h]
  exact Spec.map_id (CommRingCat.of R)

theorem cubicComplexSection_over (p : Fin 5 → ℂ) : cubicComplexSection p ≫ cubicAmbientToComplex = 𝟙 _ := by
  unfold cubicComplexSection
  rw [Category.assoc,witnessFiniteAffineEmbedding_structure,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have he : (eval p).comp (algebraMap ℂ NewtonAmbientRing) = RingHom.id ℂ := RingHom.ext eval_C
  rw [he]
  exact Spec.map_id (CommRingCat.of ℂ)

theorem cubicComplexAmbientFibre_section (f : R →ₐ[ℂ] ℂ) (p : Fin 5 → R) :
    IsPullback (pointSpec f) (cubicComplexSection (f ∘ p)) (cubicRelativeSection p) (cubicComplexAmbientFibre f) := by
  have hComm : cubicComplexSection (f ∘ p) ≫ cubicComplexAmbientFibre f = pointSpec f ≫ cubicRelativeSection p := by
    simp only [cubicComplexSection,cubicRelativeSection,Category.assoc,← cubicComplexAmbientFibre_affine]
    simp only [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun t => Spec.map (CommRingCat.ofHom t) ≫ cubicRelativeFiniteAffineEmbedding R)
      (relativeEvaluation_map f.toRingHom p)
  have hOuter : IsPullback (pointSpec f) (𝟙 _) (cubicRelativeSection p ≫ cubicRelativeAmbientProjection R) (pointSpec f) := by
    rw [cubicRelativeSection_over]
    exact IsPullback.of_vert_isIso (by simp)
  rw [← cubicComplexSection_over (f ∘ p)] at hOuter
  exact hOuter.of_bot hComm.symm (cubicComplexAmbientFibre_isPullback f)

#print axioms cubicComplexAmbientFibre_isPullback
#print axioms cubicComplexAmbientFibre_affine
#print axioms cubicComplexAmbientFibre_section

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
