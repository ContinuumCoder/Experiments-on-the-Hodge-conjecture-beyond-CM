import MumfordUpstream.StratifiedProductDeckTransport
import MumfordUpstream.MarkedWhitneyHypersurfaceFamily

/-! The actual cubic-line involution on the marked fibres is conjugate
on ordinary regular Betti cohomology along paths in a product chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set TopologicalSpace
open Mumford.CubicPlaneConfiguration Mumford.FiberBettiStalk
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily (markedRegularSet sectionPoint)
open MumfordUpstream.StratifiedProductFiber
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev p (q : CubicBranchParameter) (t : ℂ) := (branchLineFromWitness q t).toPlaneParameter
private abbrev base (q : CubicBranchParameter) (S : Set ℂ) := cubicWitnessLineProjectionMap q S
private abbrev regular (q : CubicBranchParameter) (S : Set ℂ) :=
  markedRegularSet (X := cubicWitnessLineTotal q S) (sectionPoint q)
private abbrev regBase (q : CubicBranchParameter) (S : Set ℂ) :=
  StratifiedProductFiber.markedProjection (base q S) (regular q S)

private theorem lineDeck_regular (q : CubicBranchParameter) (S : Set ℂ) (x : cubicWitnessLineTotal q S) :
    cubicWitnessLineDeck q S x ∈ regular q S ↔ x ∈ regular q S := by
  let t := x.val.1
  change ambientSignHomeomorphism x.val.2 ∉ range (sectionPoint q t) ↔
    x.val.2 ∉ range (sectionPoint q t)
  apply not_congr
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,ambientSignHomeomorphism.injective ?_⟩
    exact (ambientSign_movingSection (p q t.val).rows (p q t.val).2 i).trans hi
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [← hi]
    exact (ambientSign_movingSection (p q t.val).rows (p q t.val).2 i).symm

abbrev cubicWitnessMarkedDeck (q : CubicBranchParameter) (S : Set ℂ) :
    regular q S ≃ₜ regular q S :=
  (cubicWitnessLineDeck q S).subtype (fun z => (lineDeck_regular q S z).symm)

private abbrev topDeck (q : CubicBranchParameter) (S : Set ℂ) :
    TopCat.of (regular q S) ⟶ TopCat.of (regular q S) :=
  (TopCat.isoOfHomeo (X := TopCat.of (regular q S)) (Y := TopCat.of (regular q S))
    (cubicWitnessMarkedDeck q S)).hom

private theorem markedDeck_over (q : CubicBranchParameter) (S : Set ℂ) (x : regular q S) :
    regBase q S (topDeck q S x) = regBase q S x := rfl

/-- On the actual regular fibres of the certified line, the Betti action
of the involution is locally conjugate along every path of the marked
product. -/
theorem cubicWitnessMarkedDeck_conjugateBetti_eq
    (q : CubicBranchParameter) {S : Set ℂ} {s : S} {V : Opens (TopCat.of S)}
    (C : StratifiedProductChart (base q S) (regular q S) s V)
    {t₀ t₁ : V} (γ : Path t₀ t₁) (n : ℕ) :
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (conjugateFibreAction C.restrictMarked (topDeck q S) (markedDeck_over q S) t₀) n =
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
      (conjugateFibreAction C.restrictMarked (topDeck q S) (markedDeck_over q S) t₁) n :=
  conjugateFibreAction_betti_eq C.restrictMarked (topDeck q S) (markedDeck_over q S) γ n

#print axioms cubicWitnessMarkedDeck_conjugateBetti_eq

end
end MumfordUpstream.CubicAmbientTopology
