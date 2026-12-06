import MumfordUpstream.CubicWitnessCommonComplexBase
import Mathlib.AlgebraicGeometry.AffineSpace

/-! The actual finite polynomial chart of the compact ambient after base change. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev coefficientSpecMap {A B : Type} [CommRing A] [CommRing B] (σ : Type) (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := σ) f))

private abbrev polynomialStructuralMap (A σ : Type) [CommRing A] :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial σ A))

theorem affinePolynomialCoefficient_isPullback {A B : Type} [CommRing A] [CommRing B] (σ : Type) (f : A →+* B) :
    IsPullback (coefficientSpecMap σ f) (polynomialStructuralMap B σ) (polynomialStructuralMap A σ)
      (Spec.map (CommRingCat.ofHom f)) := by
  let i := AffineSpace.SpecIso σ (CommRingCat.of B)
  let j := AffineSpace.SpecIso σ (CommRingCat.of A)
  have h := AffineSpace.isPullback_map (n := σ) (Spec.map (CommRingCat.ofHom f))
  refine h.of_iso i j (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [AffineSpace.map_SpecMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom,Category.comp_id]
    change _ = (AffineSpace.SpecIso σ (CommRingCat.of B)).hom ≫
      Spec.map (CommRingCat.ofHom (C : B →+* MvPolynomial σ B))
    exact (Iso.hom_inv_id_assoc i _).symm.trans
      (congrArg (i.hom ≫ ·) (AffineSpace.SpecIso_inv_over (n := σ) (CommRingCat.of B)))
  · simp only [Iso.refl_hom,Category.comp_id]
    change _ = (AffineSpace.SpecIso σ (CommRingCat.of A)).hom ≫
      Spec.map (CommRingCat.ofHom (C : A →+* MvPolynomial σ A))
    exact (Iso.hom_inv_id_assoc j _).symm.trans
      (congrArg (j.hom ≫ ·) (AffineSpace.SpecIso_inv_over (n := σ) (CommRingCat.of A)))
  · simp

variable (R : Type) [CommRing R] [Algebra ℂ R]

private abbrev base := Spec (CommRingCat.of R)
private abbrev b := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
private abbrev a := coefficientSpecMap (Fin 5) (algebraMap ℂ R)
private abbrev p := polynomialStructuralMap R (Fin 5)

abbrev cubicRelativeAmbient := pullback cubicAmbientToComplex (b R)

def cubicRelativeAmbientProjection : cubicRelativeAmbient R ⟶ base R :=
  pullback.snd cubicAmbientToComplex (b R)

private theorem finiteAffineRelative_condition : (a R ≫ witnessFiniteAffineEmbedding) ≫ cubicAmbientToComplex = p R ≫ b R := by
  rw [Category.assoc,witnessFiniteAffineEmbedding_structure]
  exact (affinePolynomialCoefficient_isPullback (Fin 5) (algebraMap ℂ R)).w

def cubicRelativeFiniteAffineEmbedding : Spec (CommRingCat.of (MvPolynomial (Fin 5) R)) ⟶ cubicRelativeAmbient R :=
  pullback.lift (a R ≫ witnessFiniteAffineEmbedding) (p R) (finiteAffineRelative_condition R)

theorem cubicRelativeFiniteAffineEmbedding_isPullback :
    IsPullback (a R) (cubicRelativeFiniteAffineEmbedding R) witnessFiniteAffineEmbedding
      (pullback.fst cubicAmbientToComplex (b R)) := by
  have h : IsPullback (a R) (p R) (witnessFiniteAffineEmbedding ≫ cubicAmbientToComplex) (b R) := by
    rw [witnessFiniteAffineEmbedding_structure]
    exact affinePolynomialCoefficient_isPullback (Fin 5) (algebraMap ℂ R)
  have hComp : cubicRelativeFiniteAffineEmbedding R ≫ pullback.snd cubicAmbientToComplex (b R) = p R :=
    pullback.lift_snd _ _ _
  have h' : IsPullback (a R) (cubicRelativeFiniteAffineEmbedding R ≫ pullback.snd cubicAmbientToComplex (b R))
      (witnessFiniteAffineEmbedding ≫ cubicAmbientToComplex) (b R) := hComp.symm ▸ h
  refine h'.of_bot ?_ (IsPullback.of_hasPullback cubicAmbientToComplex (b R))
  exact (pullback.lift_fst _ _ _).symm

instance cubicRelativeFiniteAffineEmbedding_open : IsOpenImmersion (cubicRelativeFiniteAffineEmbedding R) :=
  MorphismProperty.of_isPullback (cubicRelativeFiniteAffineEmbedding_isPullback R) inferInstance

theorem cubicRelativeFiniteAffineEmbedding_over :
    cubicRelativeFiniteAffineEmbedding R ≫ cubicRelativeAmbientProjection R = p R :=
  pullback.lift_snd _ _ _

#print axioms affinePolynomialCoefficient_isPullback
#print axioms cubicRelativeFiniteAffineEmbedding_isPullback

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
