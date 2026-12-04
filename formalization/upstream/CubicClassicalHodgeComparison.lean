import MumfordUpstream.CubicWitnessIntrinsicPoleKernel
import MumfordUpstream.CubicOddHodgeType

/-! The classical filtered comparison for the fixed cubic. Only inclusion
of the Hodge level in the range of the constrained pole complex is used. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Boundary := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop
  (ambientComplement : Set ambientTop) 5

/-- A strict linear map lifts a filtered vector through any representative
space whose range contains the source filtration. -/
theorem exists_representative_of_strict_map
    {A B P : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup P]
    [Module ℂ A] [Module ℂ B] [Module ℂ P]
    (d : A →ₗ[ℂ] B) (r : P →ₗ[ℂ] A) (FA : Submodule ℂ A) (FB : Submodule ℂ B)
    (hstrict : FA.map d = FB ⊓ d.range) (hrep : FA ≤ r.range) {x : B}
    (hx : x ∈ FB) (hrange : x ∈ d.range) : ∃ p : P, d (r p) = x := by
  have hlift : x ∈ FA.map d := hstrict.symm ▸ (show x ∈ FB ⊓ d.range from ⟨hx,hrange⟩)
  obtain ⟨y,hy,rfl⟩ := hlift
  obtain ⟨p,rfl⟩ := hrep hy
  exact ⟨p,rfl⟩

/-- The fixed witness needs only the one-sided representative theorem for
the particular map from the constrained pole complex to Betti cohomology. -/
theorem compactIntrinsicOddFiltration_eq_bot_of_strict_pole_inclusion
    (F : ℤ → Submodule ℂ ComplexWitnessIH4)
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hSupportTate : (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative ≤ Frel)
    (hLocalizationStrict : Fcompl.map Boundary.hom = Frel ⊓ Boundary.hom.range)
    (hFilteredRepresentatives : Fcompl ≤ ambientPoleToComplementBetti.hom.range) :
    F 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  apply compactIntrinsicOddFiltration_eq_bot_of_pole_range F
  rintro _ ⟨x,hx,rfl⟩
  let u : compactWitnessOddIH4 := ⟨x,hx.2⟩
  have hFiltration : compactIntrinsicComplexIH4ToRelative x ∈ Frel := hSupportTate ⟨x,hx,rfl⟩
  have hRange : compactIntrinsicComplexIH4ToRelative x ∈ Boundary.hom.range :=
    ⟨(compactIntrinsicOddIH4ToComplement u).val, compactIntrinsicOddIH4ToComplement_connecting u⟩
  obtain ⟨a,ha⟩ := exists_representative_of_strict_map Boundary.hom ambientPoleToComplementBetti.hom
    Fcompl Frel hLocalizationStrict hFilteredRepresentatives hFiltration hRange
  exact ⟨a,ha⟩

/-- For the fixed cubic, comparison on the actual support and complement
maps gives the vanishing used in the weight-four Hodge argument. -/
structure WitnessClassicalFilteredComparisons (F : ℤ → Submodule ℂ ComplexWitnessIH4) where
  complementF4 : Submodule ℂ WitnessComplementBetti5
  relativeF4 : Submodule ℂ WitnessRelativeBetti6
  supportTate : (F 3 ⊓ compactWitnessOddIH4).map compactIntrinsicComplexIH4ToRelative ≤ relativeF4
  localizationStrict : complementF4.map Boundary.hom = relativeF4 ⊓ Boundary.hom.range
  constrainedPoleRepresentatives : complementF4 ≤ ambientPoleToComplementBetti.hom.range

theorem witnessOddF3_zero_classical {F : ℤ → Submodule ℂ ComplexWitnessIH4}
    (c : WitnessClassicalFilteredComparisons F) : F 3 ⊓ compactWitnessOddIH4 = ⊥ :=
  compactIntrinsicOddFiltration_eq_bot_of_strict_pole_inclusion F c.complementF4 c.relativeF4
    c.supportTate c.localizationStrict c.constrainedPoleRepresentatives

theorem witnessOdd_rational_type22_classical {F : ℤ → Submodule ℂ ComplexWitnessIH4}
    (c : WitnessClassicalFilteredComparisons F) (H : Pure compactWitnessIH4 4)
    (hHodgeLevel : ∀ p q : ℕ, 3 ≤ p → H.piece p q ≤ F 3)
    (hHodgeDeck : ∀ (p q : ℕ) {x}, x ∈ H.piece p q → compactWitnessSignComplexIH4 x ∈ H.piece p q)
    (v : compactWitnessIH4) (hv : compactWitnessSignIH4 v = -v) : v ∈ H.hodgeClasses 2 :=
  compactWitnessOdd_rational_hodge_of_filtered_zero H F hHodgeLevel hHodgeDeck
    (witnessOddF3_zero_classical c) v hv

#print axioms compactIntrinsicOddFiltration_eq_bot_of_strict_pole_inclusion
#print axioms witnessOddF3_zero_classical
#print axioms witnessOdd_rational_type22_classical

end
end MumfordUpstream.CubicIntrinsicOddComplement
