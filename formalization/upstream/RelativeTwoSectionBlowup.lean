import Mumford.CubicSupportedModification
import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Gluing the affine blowup of two finite-order sections to the complement on a separated relative ambient. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Set
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

universe u

variable {R B : Type u} [CommRing R] [CommRing B]

private abbrev A := Spec (CommRingCat.of R)
private abbrev S := Spec (CommRingCat.of B)

private def sectionInAffine (e : R →+* B) : S (B := B) ⟶ A (R := R) := Spec.map (CommRingCat.ofHom e)

theorem affineCenter_support_is_sections (e : Fin 2 → R →+* B) (he : ∀ j, Function.Surjective (e j))
    (J : Fin 2 → Ideal R) (n : ℕ) (hn : n ≠ 0) (hJ : ∀ j, (RingHom.ker (e j))^n ≤ J j ∧ J j ≤ RingHom.ker (e j)) :
    PrimeSpectrum.zeroLocus ((J 0 ⊓ J 1 : Ideal R) : Set R) =
      range (sectionInAffine (e 0)) ∪ range (sectionInAffine (e 1)) := by
  have hh (j : Fin 2) (x : A (R := R)) : J j ≤ x.asIdeal ↔ x ∈ range (sectionInAffine (e j)) := by
    have hRange : range (sectionInAffine (e j)) = PrimeSpectrum.zeroLocus (RingHom.ker (e j) : Set R) :=
      range_comap_of_surjective _ _ (he j)
    rw [hRange]
    change J j ≤ x.asIdeal ↔ RingHom.ker (e j) ≤ x.asIdeal
    constructor
    · intro hx
      have hr := Ideal.radical_mono ((hJ j).1.trans hx)
      rw [Ideal.radical_pow _ hn,x.isPrime.radical] at hr
      exact (Ideal.le_radical).trans hr
    · exact fun hx => (hJ j).2.trans hx
  ext x
  change J 0 ⊓ J 1 ≤ x.asIdeal ↔ x ∈ range (sectionInAffine (e 0)) ∨ x ∈ range (sectionInAffine (e 1))
  rw [← hh 0,← hh 1]
  exact x.isPrime.inf_le

private def sectionOutside {X : Scheme.{u}} (a : A (R := R) ⟶ X) (p : X ⟶ S (B := B))
    [IsSeparated p] (e : Fin 2 → R →+* B) (hs : ∀ j, sectionInAffine (e j) ≫ a ≫ p = 𝟙 _) : X.Opens :=
  ⟨(range (sectionInAffine (e 0) ≫ a) ∪ range (sectionInAffine (e 1) ≫ a))ᶜ, by
    have hc (j : Fin 2) : IsClosed (range (sectionInAffine (e j) ≫ a)) := by
      have h : (sectionInAffine (e j) ≫ a) ≫ p = 𝟙 _ := (Category.assoc _ _ _).trans (hs j)
      let : IsClosedImmersion ((sectionInAffine (e j) ≫ a) ≫ p) := h.symm ▸ inferInstance
      let : IsClosedImmersion (sectionInAffine (e j) ≫ a) := IsClosedImmersion.of_comp _ p
      exact (sectionInAffine (e j) ≫ a).isClosedEmbedding.isClosed_range
    exact ((hc 0).union (hc 1)).isOpen_compl⟩

private theorem sectionOutside_preimage {X : Scheme.{u}} (a : A (R := R) ⟶ X) [IsOpenImmersion a]
    (p : X ⟶ S (B := B)) [IsSeparated p] (e : Fin 2 → R →+* B)
    (he : ∀ j, Function.Surjective (e j)) (hs : ∀ j, sectionInAffine (e j) ≫ a ≫ p = 𝟙 _)
    (J : Fin 2 → Ideal R) (n : ℕ) (hn : n ≠ 0) (hJ : ∀ j, (RingHom.ker (e j))^n ≤ J j ∧ J j ≤ RingHom.ker (e j)) :
    a ⁻¹ᵁ sectionOutside a p e hs = affineCenterComplement (J 0 ⊓ J 1) := by
  ext x
  change a x ∉ range (sectionInAffine (e 0) ≫ a) ∪ range (sectionInAffine (e 1) ≫ a) ↔
    x ∉ PrimeSpectrum.zeroLocus ((J 0 ⊓ J 1 : Ideal R) : Set R)
  rw [affineCenter_support_is_sections e he J n hn hJ]
  congr! 1
  change (a x ∈ range (sectionInAffine (e 0) ≫ a) ∨ a x ∈ range (sectionInAffine (e 1) ≫ a)) ↔ _
  have hi (j : Fin 2) : a x ∈ range (sectionInAffine (e j) ≫ a) ↔ x ∈ range (sectionInAffine (e j)) :=
    ⟨fun ⟨y,hy⟩ => ⟨y,a.isOpenEmbedding.injective hy⟩,fun ⟨y,hy⟩ => ⟨y,congrArg a hy⟩⟩
  exact or_congr (hi 0) (hi 1)

/-- Away from the two sections the affine modification is the identity.
The section images are closed in the whole ambient by separatedness. -/
def relativeTwoSectionModification {X : Scheme.{u}} (a : A (R := R) ⟶ X) [IsOpenImmersion a]
    (p : X ⟶ S (B := B)) [IsSeparated p] (e : Fin 2 → R →+* B)
    (he : ∀ j, Function.Surjective (e j)) (hs : ∀ j, sectionInAffine (e j) ≫ a ≫ p = 𝟙 _)
    (J : Fin 2 → Ideal R) (n : ℕ) (hn : n ≠ 0) (hJ : ∀ j, (RingHom.ker (e j))^n ≤ J j ∧ J j ≤ RingHom.ker (e j)) :
    OpenModification X where
  baseOpen := A
  localModel := ReesGrading.Construction.affineBlowup (J 0 ⊓ J 1)
  baseInclusion := a
  localMap := ReesGrading.Construction.affineBlowupToSpec (J 0 ⊓ J 1)
  outside := sectionOutside a p e hs
  baseInclusion_open := inferInstance
  cover := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ range (sectionInAffine (e 0) ≫ a) ∪ range (sectionInAffine (e 1) ≫ a)
    · left
      rcases hx with ⟨y,rfl⟩ | ⟨y,rfl⟩
      · exact ⟨sectionInAffine (e 0) y,rfl⟩
      · exact ⟨sectionInAffine (e 1) y,rfl⟩
    · exact Or.inr hx
  overlap_iso := by
    rw [sectionOutside_preimage a p e he hs J n hn hJ]
    exact affineBlowup_centerComplement_isIso _

theorem relativeTwoSectionModification_outside {X : Scheme.{u}} (a : A (R := R) ⟶ X) [IsOpenImmersion a]
    (p : X ⟶ S (B := B)) [IsSeparated p] (e : Fin 2 → R →+* B)
    (he : ∀ j, Function.Surjective (e j)) (hs : ∀ j, sectionInAffine (e j) ≫ a ≫ p = 𝟙 _)
    (J : Fin 2 → Ideal R) (n : ℕ) (hn : n ≠ 0) (hJ : ∀ j, (RingHom.ker (e j))^n ≤ J j ∧ J j ≤ RingHom.ker (e j)) :
    a ⁻¹ᵁ (relativeTwoSectionModification a p e he hs J n hn hJ).outside = affineCenterComplement (J 0 ⊓ J 1) :=
  sectionOutside_preimage a p e he hs J n hn hJ

theorem relativeTwoSectionModification_proper [IsNoetherianRing R] {X : Scheme.{u}}
    (a : A (R := R) ⟶ X) [IsOpenImmersion a]
    (p : X ⟶ S (B := B)) [IsSeparated p] (e : Fin 2 → R →+* B)
    (he : ∀ j, Function.Surjective (e j)) (hs : ∀ j, sectionInAffine (e j) ≫ a ≫ p = 𝟙 _)
    (J : Fin 2 → Ideal R) (n : ℕ) (hn : n ≠ 0) (hJ : ∀ j, (RingHom.ker (e j))^n ≤ J j ∧ J j ≤ RingHom.ker (e j)) :
    IsProper (relativeTwoSectionModification a p e he hs J n hn hJ).toBase := by
  let M := relativeTwoSectionModification a p e he hs J n hn hJ
  let : IsProper M.localMap := inferInstanceAs (IsProper (ReesGrading.Construction.affineBlowupToSpec (J 0 ⊓ J 1)))
  exact OpenModification.toBase_isProper M

#print axioms relativeTwoSectionModification_proper

end
end Mumford.Cubic.Toric
