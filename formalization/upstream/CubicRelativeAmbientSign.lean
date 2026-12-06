import MumfordUpstream.CubicRelativeCorrectedAmbient
import MumfordUpstream.CubicRelativeCenterSign
import MumfordUpstream.CubicWitnessAffineSign
import MumfordUpstream.RelativeSectionPoint

/-! The covering involution on the compact relative ambient preserves its original affine chart and marked sections. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

variable (R : Type) [CommRing R] [Algebra ℂ R]

private abbrev π := cubicRelativeAmbientProjection R
private abbrev h := pullback.fst cubicAmbientToComplex (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

private theorem ambientSign_over_complex : cubicAmbientSign ≫ cubicAmbientToComplex = cubicAmbientToComplex := by
  rw [cubicAmbient_structure_eq]
  exact Over.w cubicAmbientSignOver

def cubicRelativeAmbientSign : cubicRelativeAmbient R ⟶ cubicRelativeAmbient R :=
  pullback.lift (h R ≫ cubicAmbientSign) (π R) (by
    rw [Category.assoc,ambientSign_over_complex]
    exact pullback.condition)

@[reassoc] theorem cubicRelativeAmbientSign_fst : cubicRelativeAmbientSign R ≫ h R = h R ≫ cubicAmbientSign :=
  pullback.lift_fst _ _ _

@[reassoc] theorem cubicRelativeAmbientSign_over : cubicRelativeAmbientSign R ≫ π R = π R :=
  pullback.lift_snd _ _ _

theorem cubicRelativeAmbientSign_sq : cubicRelativeAmbientSign R ≫ cubicRelativeAmbientSign R = 𝟙 _ := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ h R = _
    rw [Category.assoc,cubicRelativeAmbientSign_fst,cubicRelativeAmbientSign_fst_assoc,cubicAmbientSign_sq,
      Category.comp_id,Category.id_comp]
  · change (_ ≫ _) ≫ π R = _
    rw [Category.assoc,cubicRelativeAmbientSign_over,cubicRelativeAmbientSign_over,Category.id_comp]
    rfl

def cubicRelativeAffineSign : Spec (CommRingCat.of (RelativeNewtonCoordinates R)) ⟶ Spec (CommRingCat.of (RelativeNewtonCoordinates R)) :=
  Spec.map (CommRingCat.ofHom (relativeDeckPolynomial 4).toRingHom)

theorem cubicRelativeAffineSign_sq : cubicRelativeAffineSign R ≫ cubicRelativeAffineSign R = 𝟙 _ := by
  have he : (relativeDeckPolynomial (R := R) 4).toRingHom.comp (relativeDeckPolynomial 4).toRingHom = RingHom.id _ :=
    RingHom.ext (relativeDeckPolynomial_involutive 4)
  unfold cubicRelativeAffineSign
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,he]
  exact Spec.map_id _

omit [Algebra ℂ R] in
private theorem coefficientMap_deck {S : Type} [CommRing S] (f : R →+* S) :
    (MvPolynomial.map (σ := Fin 5) f).comp (relativeDeckPolynomial (R := R) 4).toRingHom =
      (relativeDeckPolynomial (R := S) 4).toRingHom.comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.map f (relativeDeckPolynomial 4 (C r)) = relativeDeckPolynomial 4 (MvPolynomial.map f (C r))
    rw [relativeDeckPolynomial_constant,MvPolynomial.map_C,relativeDeckPolynomial_constant]
  · intro i
    let t := MvPolynomial.map (σ := Fin 5) f
    change t (relativeDeckPolynomial 4 (X i)) = relativeDeckPolynomial 4 (t (X i))
    have hX : t (X i) = X i := MvPolynomial.map_X _ _
    rw [hX]
    by_cases hi : i = 4
    · have h₀ : relativeDeckPolynomial (R := R) 4 (X i) = -(X i) := (relativeDeckPolynomial_X 4 i).trans (if_pos hi)
      have h₁ : relativeDeckPolynomial (R := S) 4 (X i) = -(X i) := (relativeDeckPolynomial_X 4 i).trans (if_pos hi)
      exact (congrArg t h₀).trans ((t.map_neg _).trans ((congrArg Neg.neg hX).trans h₁.symm))
    · have h₀ : relativeDeckPolynomial (R := R) 4 (X i) = X i := (relativeDeckPolynomial_X 4 i).trans (if_neg hi)
      have h₁ : relativeDeckPolynomial (R := S) 4 (X i) = X i := (relativeDeckPolynomial_X 4 i).trans (if_neg hi)
      exact (congrArg t h₀).trans (hX.trans h₁.symm)

theorem cubicRelativeAffineSign_embedding :
    cubicRelativeAffineSign R ≫ cubicRelativeFiniteAffineEmbedding R =
      cubicRelativeFiniteAffineEmbedding R ≫ cubicRelativeAmbientSign R := by
  let e := cubicRelativeFiniteAffineEmbedding R
  let a := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 5) (algebraMap ℂ R)))
  have hE : e ≫ h R = a ≫ witnessFiniteAffineEmbedding := (cubicRelativeFiniteAffineEmbedding_isPullback R).w.symm
  have hA : cubicRelativeAffineSign R ≫ a = a ≫ witnessFiniteAffineSign := by
    unfold cubicRelativeAffineSign witnessFiniteAffineSign a
    rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    exact congrArg (Spec.map ∘ CommRingCat.ofHom) (coefficientMap_deck ℂ (algebraMap ℂ R)).symm
  apply pullback.hom_ext
  · change (_ ≫ e) ≫ h R = (e ≫ _) ≫ h R
    rw [Category.assoc,Category.assoc,cubicRelativeAmbientSign_fst,hE,← Category.assoc,hA,
      Category.assoc,witnessFiniteAffineSign_embedding,← Category.assoc]
    exact (congrArg (· ≫ cubicAmbientSign) hE.symm).trans (Category.assoc _ _ _)
  · change (_ ≫ e) ≫ π R = (e ≫ _) ≫ π R
    rw [Category.assoc,Category.assoc,cubicRelativeAmbientSign_over,cubicRelativeFiniteAffineEmbedding_over]
    unfold cubicRelativeAffineSign
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (Spec.map ∘ CommRingCat.ofHom) (RingHom.ext (relativeDeckPolynomial_constant 4))

omit [Algebra ℂ R] in
private theorem eval_deck_fixed (p : Fin 5 → R) (hp : p 4 = 0) :
    (eval p).comp (relativeDeckPolynomial (R := R) 4).toRingHom = eval p := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change eval p (relativeDeckPolynomial 4 (C r)) = eval p (C r)
    rw [relativeDeckPolynomial_constant]
  · intro i
    change eval p (relativeDeckPolynomial 4 (X i)) = eval p (X i)
    by_cases hi : i = 4
    · have h₀ : relativeDeckPolynomial (R := R) 4 (X i) = -(X i) := (relativeDeckPolynomial_X 4 i).trans (if_pos hi)
      have h₁ : eval p (X i) = 0 := (eval_X i).trans ((congrArg p hi).trans hp)
      exact (congrArg (eval p) h₀).trans (((eval p).map_neg _).trans ((congrArg Neg.neg h₁).trans (neg_zero.trans h₁.symm)))
    · have h₀ : relativeDeckPolynomial (R := R) 4 (X i) = X i := (relativeDeckPolynomial_X 4 i).trans (if_neg hi)
      exact congrArg (eval p) h₀

theorem cubicRelativeAmbientSign_section (p : Fin 5 → R) (hp : p 4 = 0) :
    cubicRelativeSection p ≫ cubicRelativeAmbientSign R = cubicRelativeSection p := by
  have hEval := eval_deck_fixed R p hp
  unfold cubicRelativeSection
  rw [Category.assoc,← cubicRelativeAffineSign_embedding,← Category.assoc,cubicRelativeAffineSign,
    ← Spec.map_comp,← CommRingCat.ofHom_comp,hEval]

#print axioms cubicRelativeAmbientSign_sq
#print axioms cubicRelativeAffineSign_embedding
#print axioms cubicRelativeAmbientSign_section

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
