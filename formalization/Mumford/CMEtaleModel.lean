import Mumford.CMEtaleCharacters
import Mumford.EtaleRegularRepresentation
import Mathlib.RingTheory.Artinian.Module

/-! # A polarized diagonal algebra supplies a CM field-product model -/

namespace Mumford.CMEtaleModel

open NumberField Mumford.CMEtaleCharacters Mumford.EtaleRegularRepresentation

noncomputable section

universe uE uω uU

variable {E : Type uE} {ω : Type uω} {U : Type uU} [CommRing E] [Algebra ℚ E]
  [AddCommGroup U] [Module ℚ U]

/-- A rank-one regular representation of a finite product of CM fields. -/
structure CMRegularModel (ρ : E →ₐ[ℚ] Module.End ℚ U) where
  n : ℕ
  K : Fin n → Type uE
  [fields : ∀ i, Field (K i)]
  [numberFields : ∀ i, NumberField (K i)]
  [CMFields : ∀ i, IsCMField (K i)]
  algebraFactors : E ≃ₐ[ℚ] (∀ i, K i)
  comparison : U ≃ₗ[ℚ] (∀ i, K i)
  intertwines : ∀ a x, comparison (ρ a x) = algebraFactors a * comparison x

attribute [instance] CMRegularModel.fields CMRegularModel.numberFields CMRegularModel.CMFields

private def fieldAt (I : MaximalSpectrum E) : Type uE := E ⧸ I.asIdeal

private noncomputable instance (I : MaximalSpectrum E) : Field (fieldAt I) :=
  letI := I.isMaximal
  Ideal.Quotient.field _

private def fieldAtEquiv (I : MaximalSpectrum E) : fieldAt I ≃+* (E ⧸ I.asIdeal) :=
  RingEquiv.refl _

private def mkField (I : MaximalSpectrum E) : E →+* fieldAt I :=
  (fieldAtEquiv I).symm.toRingHom.comp (Ideal.Quotient.mk I.asIdeal)

private instance (I : MaximalSpectrum E) : CharZero (fieldAt I) :=
  charZero_of_injective_ringHom ((mkField I).comp (algebraMap ℚ E)).injective

private noncomputable instance (I : MaximalSpectrum E) : Algebra ℚ (fieldAt I) := DivisionRing.toRatAlgebra

private noncomputable instance (I : MaximalSpectrum E) : Module ℚ (fieldAt I) := Algebra.toModule

private instance fieldAt_numberField [FiniteDimensional ℚ E] (I : MaximalSpectrum E) : NumberField (fieldAt I) where
  to_finiteDimensional := by
    let f : E →ₗ[ℚ] fieldAt I := (mkField I).toRatAlgHom.toLinearMap
    have hf : Function.Surjective f := (fieldAtEquiv I).symm.surjective.comp Ideal.Quotient.mk_surjective
    exact Module.Finite.of_surjective (R := ℚ) (S := ℚ) (M := E) (P := fieldAt I) f hf

/-- A finite rational algebra, faithfully represented in its degree, has
an actual rank-one CM field-product model when its complex characters are
nonreal and complex conjugation descends in the given coordinates. -/
theorem exists_CMRegularModel [FiniteDimensional ℚ U] [FiniteDimensional ℚ E]
    (ρ : E →ₐ[ℚ] Module.End ℚ U) (hρ : Function.Injective ρ)
    (hdim : Module.finrank ℚ U = Module.finrank ℚ E)
    (η : E →ₐ[ℚ] (ω → ℂ)) (hη : Function.Injective η)
    (hStar : ∀ a : E, ∃ b : E, ∀ w, η b w = star (η a w))
    (hEveryCharacter : ∀ φ : E →ₐ[ℚ] ℂ, ∃ w, ∀ a, φ a = η a w)
    (hNonreal : ∀ φ : E →ₐ[ℚ] ℂ, ¬ ∀ a, star (φ a) = φ a) :
    Nonempty (CMRegularModel ρ) := by
  classical
  let : IsArtinianRing E := IsArtinianRing.of_finite ℚ E
  let : IsReduced E := isReduced_of_injective η hη
  let G := MaximalSpectrum E
  let : Fintype G := Fintype.ofFinite G
  let n := Fintype.card G
  let I := (Fintype.equivFin G).symm
  let K (i : Fin n) := fieldAt (I i)
  let : ∀ i, Field (K i) := fun i => inferInstanceAs (Field (fieldAt (I i)))
  let : ∀ i, NumberField (K i) := fun i => fieldAt_numberField (I i)
  let e₀ := (IsArtinianRing.equivPi E).toRingEquiv.trans (RingEquiv.piCongrRight fun i => (fieldAtEquiv i).symm)
  let e : E ≃ₐ[ℚ] (∀ i, K i) :=
    e₀.toRatAlgEquiv.trans (AlgEquiv.piCongrLeft ℚ fieldAt I).symm
  obtain ⟨σ, hσ⟩ := exists_coefficientConjugation η hη hStar
  let φ := η.comp e.symm.toAlgHom
  let τ := e.symm.trans (σ.trans e)
  have hτ (a w) : φ (τ a) w = star (φ a w) := by
    change η (e.symm (e (σ (e.symm a)))) w = _
    rw [e.symm_apply_apply]
    exact hσ _ _
  have hConj (f : (∀ i, K i) →ₐ[ℚ] ℂ) (x : ∀ i, K i) : f (τ x) = star (f x) := by
    obtain ⟨w, hw⟩ := hEveryCharacter (f.comp e.toAlgHom)
    change (f.comp e.toAlgHom) (σ (e.symm x)) = star (f x)
    rw [hw, hσ, ← hw]
    simp
  have hn (f : (∀ i, K i) →ₐ[ℚ] ℂ) : ¬ ∀ a, star (f a) = f a := by
    intro h
    apply hNonreal (f.comp e.toAlgHom)
    intro a
    exact h (e a)
  let : ∀ i, IsCMField (K i) := factors_CM_of_character_conjugation K φ
    (hη.comp e.symm.injective) τ hτ hConj hn
  let ρK := ρ.comp e.symm.toAlgHom
  obtain ⟨f, hf⟩ := exists_fieldProduct_regularModel K ρK (hρ.comp e.symm.injective)
    (hdim.trans e.toLinearEquiv.finrank_eq)
  refine ⟨{ n := n, K := K, algebraFactors := e, comparison := f, intertwines := fun a x => ?_ }⟩
  have h := hf (e a) x
  change f (ρ (e.symm (e a)) x) = _ at h
  rwa [e.symm_apply_apply] at h

#print axioms exists_CMRegularModel

end

end Mumford.CMEtaleModel
