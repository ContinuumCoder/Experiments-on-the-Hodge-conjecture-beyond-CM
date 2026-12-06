import MumfordUpstream.CubicRelativeCommonModification
import MumfordUpstream.CubicRelativeToricScheme
import MumfordUpstream.CubicRelativeExceptionalOpen

/-! The original exceptional complement agrees with the toric coordinate complement on the relative comparison. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

variable {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R]
private abbrev P := RelativeNewtonCoordinates R
private abbrev sMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)

private theorem preimage_centerComplement {A B : Type} [CommRing A] [CommRing B] (I : Ideal A) (φ : A →+* B) :
    (sMap φ) ⁻¹ᵁ affineCenterComplement I = affineCenterComplement (I.map φ) := by
  ext y
  change (¬ I ≤ y.asIdeal.comap φ) ↔ ¬ I.map φ ≤ y.asIdeal
  rw [Ideal.map_le_iff_le_comap]

variable (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
variable (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := cubicRelativeCorrectedModification e p he D hD
private abbrev I := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)

theorem relativeCommonModification_outside_eq {B : Type} [CommRing B] {W : Scheme.{0}}
    (f g : P (R := R) →+* B) (π : W ⟶ Spec (CommRingCat.of B))
    (a : W ⟶ (M e p he D hD).globalModel) (b : W ⟶ cubicRelativeToricScheme R)
    (ha : a ≫ (M e p he D hD).toBase = π ≫ sMap g ≫ cubicRelativeFiniteAffineEmbedding R)
    (hb : b ≫ relativeToricToAffine R = π ≫ sMap f)
    (hI : (I e D).map g = (relativeAmpleMonomialIdeal R).map f) :
    (a ≫ (M e p he D hD).toBase) ⁻¹ᵁ (M e p he D hD).outside =
      (b ≫ relativeToricToAffine R) ⁻¹ᵁ affineCenterComplement (relativeAmpleMonomialIdeal R) := by
  have hU : cubicRelativeFiniteAffineEmbedding R ⁻¹ᵁ (M e p he D hD).outside = affineCenterComplement (I e D) := by
    unfold M cubicRelativeCorrectedModification
    apply relativeTwoSectionModification_outside
  rw [ha,hb,Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage,hU,Scheme.Hom.comp_preimage,
    preimage_centerComplement,preimage_centerComplement,hI]

/-- On a common Newton chart the genuine exceptional complement is
exactly the nonvanishing locus of the corresponding coordinate product. -/
theorem relativeCommonModification_chartOutside_eq {B : Type} [CommRing B] {W : Scheme.{0}}
    (f g : P (R := R) →+* B) (π : W ⟶ Spec (CommRingCat.of B))
    (a : W ⟶ (M e p he D hD).globalModel) (b : W ⟶ cubicRelativeToricScheme R)
    (ha : a ≫ (M e p he D hD).toBase = π ≫ sMap g ≫ cubicRelativeFiniteAffineEmbedding R)
    (hb : b ≫ relativeToricToAffine R = π ≫ sMap f)
    (hI : (I e D).map g = (relativeAmpleMonomialIdeal R).map f)
    (k : Fin 29) (S : CommRingCat.{0}) (j : Spec S ⟶ W) (v : CommRingCat.of (P (R := R)) ⟶ S)
    (hj : j ≫ b = Spec.map v ≫ relativeToricPolynomialChart R k) :
    (j ≫ a ≫ (M e p he D hD).toBase) ⁻¹ᵁ (M e p he D hD).outside =
      (Spec.map v) ⁻¹ᵁ PrimeSpectrum.basicOpen (relativeExceptionalBoundaryEquation (A := R) k) := by
  rw [Scheme.Hom.comp_preimage,relativeCommonModification_outside_eq e p he D hD f g π a b ha hb hI,
    ← Scheme.Hom.comp_preimage,← Category.assoc j,hj,Category.assoc,relativeToricPolynomialChart_toAffine R k,
    Scheme.Hom.comp_preimage,relativeToricPreimage_centerComplement]

#print axioms relativeCommonModification_outside_eq
#print axioms relativeCommonModification_chartOutside_eq

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
