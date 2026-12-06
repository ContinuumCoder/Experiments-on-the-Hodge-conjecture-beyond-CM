import MumfordUpstream.ProperRationalMapValuationStalk
import MumfordUpstream.LocalizedFormNoPoles

/-! The canonical maps from actual height-one localizations factor a
generic point map to a proper complex scheme. -/

namespace MumfordUpstream.ProperAffineValuativeLift

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.ProperRationalMapValuationStalk MumfordUpstream.LocalizedFormNoPoles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {A L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [UniqueFactorizationMonoid A] [Field L] [Algebra A L] [IsFractionRing A L]
  [Algebra ℂ A] [Algebra ℂ L] [IsScalarTower ℂ A L]

abbrev complexStructure (B : Type) [CommRing B] [Algebra ℂ B] :
    Spec (.of B) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ B))

/-- Factor the given generic morphism through the canonical point map
from the fraction field to each actual height-one localization. -/
theorem exists_heightOne_lift {Y : Scheme} (sY : Y ⟶ Spec (.of ℂ))
    [IsProper sY] (g : Spec (.of L) ⟶ Y) (hg : g ≫ sY = complexStructure L)
    (P : Ideal A) [P.IsPrime] (hP : P.height = 1) :
    ∃ f : Spec (.of (Localization.AtPrime P)) ⟶ Y,
      f ≫ sY = complexStructure (Localization.AtPrime P) ∧
      Spec.map (CommRingCat.ofHom (primeLocalizationToFraction (L := L) P).toRingHom) ≫ f = g := by
  let B := Localization.AtPrime P
  let hDVR : IsDiscreteValuationRing B := heightOne_isDiscreteValuationRing P hP
  let c := primeLocalizationToFraction (L := L) P
  let : Algebra B L := c.toRingHom.toAlgebra
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ =>
    (primeLocalizationToFraction_apply (L := L) P _).symm)
  let : IsFractionRing B L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl B L
  have hval : ValuativeCriterion sY := by
    have h : IsProper sY := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let sq : ValuativeCommSq sY :=
    { R := B
      K := L
      i₁ := g
      i₂ := complexStructure B
      commSq := ⟨by
        rw [hg]
        change complexStructure L =
          Spec.map (CommRingCat.ofHom c.toRingHom) ≫ complexStructure B
        unfold complexStructure
        rw [← Spec.map_comp]
        congr 1
        apply CommRingCat.hom_ext
        ext z
        exact (c.commutes z).symm⟩ }
  obtain ⟨f,h₁,h₂⟩ := (hval.existence sq).exists_lift
  exact ⟨f,h₂,h₁⟩

#print axioms exists_heightOne_lift

end
end MumfordUpstream.ProperAffineValuativeLift
