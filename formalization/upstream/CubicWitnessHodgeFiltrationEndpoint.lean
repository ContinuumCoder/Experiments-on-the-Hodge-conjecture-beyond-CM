import MumfordUpstream.CubicWitnessHodgeIdealReduction

/-! The pure Hodge filtration on the actual middle intersection
cohomology of the compact cubic. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The decreasing filtration of the pure Hodge decomposition, indexed
by the first Hodge index. -/
def compactWitnessHodgeFiltration (H : Pure compactWitnessIH4 4) (k : ℤ) :
    Submodule ℂ ComplexWitnessIH4 :=
  ⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_ : k ≤ (p : ℤ)), H.piece p q

theorem hodgePiece_le_compactWitnessHodgeFiltration
    (H : Pure compactWitnessIH4 4) (p q : ℕ) {k : ℤ} (hk : k ≤ (p : ℤ)) :
    H.piece p q ≤ compactWitnessHodgeFiltration H k :=
  le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hk le_rfl))

theorem compactWitnessHodgeFiltration_antitone (H : Pure compactWitnessIH4 4) :
    Antitone (compactWitnessHodgeFiltration H) := by
  intro j k hjk
  exact iSup_le fun p => iSup_le fun q => iSup_le fun hk =>
    hodgePiece_le_compactWitnessHodgeFiltration H p q (hjk.trans hk)

private abbrev δ := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop
  (ambientComplement : Set ambientTop) 5

/-- The genuine weight-four Hodge filtration supplies every component
with first index at least three in the fixed two-germ pole argument. -/
theorem witnessOdd_type22_of_hodgeFiltration_and_localIdeals
    (A : WitnessHodgeIdealTerms) (H : Pure compactWitnessIH4 4)
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hFcompl : Fcompl ≤ A.filteredBettiMap.hom.range)
    (hSupportTate : (compactWitnessHodgeFiltration H 3).map compactIntrinsicComplexIH4ToRelative ≤ Frel)
    (hStrict : Fcompl.map δ.hom = Frel ⊓ δ.hom.range)
    (hDeck : ∀ (p q : ℕ) {x}, x ∈ H.piece p q → compactWitnessSignComplexIH4 x ∈ H.piece p q)
    (x : compactWitnessIH4) (hx : compactWitnessSignIH4 x = -x) : x ∈ H.hodgeClasses 2 :=
  witnessOdd_type22_of_localHodgeIdeals A H (compactWitnessHodgeFiltration H) Fcompl Frel
    hFcompl ((Submodule.map_mono inf_le_left).trans hSupportTate) hStrict
    (fun p q hp => hodgePiece_le_compactWitnessHodgeFiltration H p q (by exact_mod_cast hp))
    hDeck x hx

#print axioms compactWitnessHodgeFiltration_antitone
#print axioms witnessOdd_type22_of_hodgeFiltration_and_localIdeals

end
end MumfordUpstream.CubicIntrinsicOddComplement
