import MumfordUpstream.LocalSystemPathTransport

/-! A monodromy-invariant common kernel can be tested by independently
transported dual classes from a single marked fibre. -/

namespace MumfordUpstream

open CategoryTheory
open Mumford.DeligneIntersectionComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s

/-- The transported tests detect the same quotient at a different
stalk even when the paths of the individual tests differ. -/
theorem quotient_zero_of_independently_transported_dual_tests
    {S : TopCat.{0}} {L Q : RationalSheaves S} (τ : LocalSystemPathTransport L)
    (ρ : LocalSystemPathTransport Q) (q : L ⟶ Q) {a b : S}
    (cupZero : ∀ s : S, (ST s).obj L → (ST s).obj L → Prop)
    (hCup : ∀ {s t : S} (p : Path.Homotopic.Quotient s t) (x y : (ST s).obj L),
      cupZero t (τ.along p x) (τ.along p y) ↔ cupZero s x y)
    (hq : ∀ {s t : S} (p : Path.Homotopic.Quotient s t) (x : (ST s).obj L),
      (ST t).map q (τ.along p x) = ρ.along p ((ST s).map q x))
    (K : (ST b).obj L → Prop)
    (hLoop : ∀ (p : Path.Homotopic.Quotient b b) (x : (ST b).obj L),
      K x → K (τ.along p x))
    {I : Type} (v : I → (ST a).obj L) (p : I → Path.Homotopic.Quotient a b)
    (e : Path.Homotopic.Quotient a b)
    (hDetect : ∀ x : (ST a).obj L, (∀ i, cupZero a (v i) x) → (ST a).map q x = 0)
    (hTest : ∀ i x, K x → cupZero b (τ.along (p i) (v i)) x)
    (y : (ST b).obj L) (hy : K y) : (ST b).map q y = 0 := by
  let x := τ.along e.symm y
  have hx : τ.along e x = y := by
    rw [show τ.along e x = τ.along (e.symm.trans e) y from (τ.along_trans _ _ _).symm,
      Path.Homotopic.Quotient.symm_trans, τ.along_refl]
  have hZ : (ST a).map q x = 0 := by
    apply hDetect
    intro i
    apply (hCup (p i) (v i) x).mp
    apply hTest
    rw [show τ.along (p i) x = τ.along (e.symm.trans (p i)) y from (τ.along_trans _ _ _).symm]
    exact hLoop (e.symm.trans (p i)) y hy
  rw [← hx, hq, hZ, map_zero]

#print axioms quotient_zero_of_independently_transported_dual_tests

end
end MumfordUpstream
