import MumfordUpstream.CubicOddRelativeCohomology
import MumfordUpstream.RelativeBettiCoefficientExtension

/-! # Scalar extension of odd classes of the actual compact pair -/

namespace MumfordUpstream.CubicOddRelativeCohomology

open CategoryTheory Set RelativeBettiCoefficientExtension CubicAmbientTopology
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped TensorProduct

noncomputable section

private abbrev ambient := ambientTop
private abbrev complement : Set ambient := ambientComplement
private abbrev cubicDeck : ambient ⟶ ambient := (TopCat.isoOfHomeo ambientSignHomeomorphism).hom
private abbrev deckMaps : MapsTo cubicDeck complement complement :=
  fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property

variable (K : Type) [Field K] [Algebra ℚ K]

abbrev actualDeckOnDegreeSix := relativeSingularCohomologyMap (ModuleCat.of K K) cubicDeck deckMaps 6

abbrev actualRelativeOddSix := negativeSubmodule (actualDeckOnDegreeSix K).hom

private def ambientRelativeCoefficientMap := relativeCohomologyCoefficientMap K ambient complement 6

/-- Complexifying the rational minus eigenspace maps into the minus
eigenspace of the relative Betti cohomology with complex coefficients. -/
def compactCubicOddRelativeCoefficientMap :
    K ⊗[ℚ] actualRelativeOddSix ℚ →ₗ[K] actualRelativeOddSix K :=
  ((ambientRelativeCoefficientMap K).comp ((actualRelativeOddSix ℚ).subtype.baseChange K)).codRestrict
    (actualRelativeOddSix K) fun a => by
      apply (mem_negativeSubmodule (actualDeckOnDegreeSix K).hom _).2
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        simp only [LinearMap.comp_apply, map_add] at ha hb ⊢
        rw [ha, hb, neg_add]
      | tmul r a =>
        change actualDeckOnDegreeSix K (ambientRelativeCoefficientMap K
          ((actualRelativeOddSix ℚ).subtype.baseChange K (r ⊗ₜ[ℚ] a))) = _
        rw [LinearMap.baseChange_tmul]
        have h := relativeCohomologyCoefficientMap_naturality K cubicDeck deckMaps 6 (r ⊗ₜ[ℚ] a.val)
        have hs := (mem_negativeSubmodule (actualDeckOnDegreeSix ℚ).hom _).1 a.property
        change (actualDeckOnDegreeSix ℚ) a.val = -a.val at hs
        change (actualDeckOnDegreeSix K) (ambientRelativeCoefficientMap K (r ⊗ₜ[ℚ] a.val)) =
          -(ambientRelativeCoefficientMap K (r ⊗ₜ[ℚ] a.val))
        change (actualDeckOnDegreeSix K) (ambientRelativeCoefficientMap K (r ⊗ₜ[ℚ] a.val)) =
          ambientRelativeCoefficientMap K ((actualDeckOnDegreeSix ℚ).hom.baseChange K (r ⊗ₜ[ℚ] a.val)) at h
        rw [h, LinearMap.baseChange_tmul, hs, TensorProduct.tmul_neg, map_neg]

theorem compactCubicOddRelativeCoefficientMap_injective :
    Function.Injective (compactCubicOddRelativeCoefficientMap K) := by
  intro a b h
  have hs : Function.Injective ((actualRelativeOddSix ℚ).subtype.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap (actualRelativeOddSix ℚ).subtype Subtype.val_injective
  apply hs
  apply relativeCohomologyCoefficientMap_injective K ambient complement 6
  exact congrArg Subtype.val h

#print axioms compactCubicOddRelativeCoefficientMap_injective

end

end MumfordUpstream.CubicOddRelativeCohomology
