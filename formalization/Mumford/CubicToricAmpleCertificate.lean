import Mumford.CubicToricAmpleData

/-! A strictly convex support function for the same Newton fan. The
nearest edge monomials give primitive generators of the affine chart
monoids and introduce no new charts in the projective cover. -/

namespace Mumford.Cubic.Toric

open Matrix
open scoped Matrix

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def primitiveChartCharacter (a : Fin 29) (i : Fin 5) : LatticeCharacter :=
  fun j => inverseRows a j i

def ampleEdgeCharacter (a : Fin 29) (i : Fin 5) : LatticeCharacter :=
  ampleVertexCharacter a + primitiveChartCharacter a i

theorem ampleVertexCharacter_nonneg (a : Fin 29) (j : Fin 5) :
    0 ≤ ampleVertexCharacter a j := by
  revert a j
  decide

theorem ampleEdgeCharacter_nonneg (a : Fin 29) (i j : Fin 5) :
    0 ≤ ampleEdgeCharacter a i j := by
  revert a i j
  decide

/-- Each linear piece achieves the common minimum on its own rays
and is strictly larger at every other ray. -/
theorem ampleVertex_support (a : Fin 29) (p : Fin 11) :
    if rayInChart p a then characterPairing (ampleVertexCharacter a) p = ampleRayHeight p
    else ampleRayHeight p < characterPairing (ampleVertexCharacter a) p := by
  revert a p
  decide

theorem ampleEdge_support (a : Fin 29) (i : Fin 5) (p : Fin 11) :
    ampleRayHeight p ≤ characterPairing (ampleEdgeCharacter a i) p := by
  revert a i p
  decide

theorem primitiveChartCharacter_powers (a : Fin 29) (i : Fin 5) :
    chartCharacterPowers a (primitiveChartCharacter a i) = Pi.single i 1 := by
  have h : primitiveChartCharacter a i = chartCharacterOfPowers a (Pi.single i 1) := by
    funext j
    rw [chartCharacterOfPowers,mulVec_single_one]
    rfl
  rw [h,chartCharacterPowers_characterOfPowers]

private def ampleEdgeValid (a : Fin 29) (i : Fin 5) (edge : Option (Fin 29 × Fin 22)) : Prop :=
    match edge with
    | none => ∀ j, 0 ≤ primitiveChartCharacter a i j
    | some (b,n) => 1 ≤ n.val ∧ ∀ j,
        (n.val : ℤ) * ampleEdgeCharacter a i j =
          (n.val - 1 : ℕ) * ampleVertexCharacter a j + ampleVertexCharacter b j

private instance (a : Fin 29) (i : Fin 5) (edge : Option (Fin 29 × Fin 22)) :
    Decidable (ampleEdgeValid a i edge) := by
  cases edge with
  | none => exact inferInstanceAs (Decidable (∀ j, 0 ≤ primitiveChartCharacter a i j))
  | some r =>
    obtain ⟨b,n⟩ := r
    exact inferInstanceAs (Decidable (1 ≤ n.val ∧ ∀ j,
      (n.val : ℤ) * ampleEdgeCharacter a i j =
          (n.val - 1 : ℕ) * ampleVertexCharacter a j + ampleVertexCharacter b j))

/-- Every primitive direction either is an ambient monomial or gives
an integral interior point of one vertex edge. The integer equation
gives a power of that monomial as a product of vertex monomials. -/
theorem ampleEdge_radical_certificate (a : Fin 29) (i : Fin 5) :
    ampleEdgeValid a i (ampleEdgeVertex a i) := by
  revert a i
  decide

theorem ampleVertex_ratio_regular (a b : Fin 29) (i : Fin 5) :
    0 ≤ chartCharacterPowers a (ampleVertexCharacter b - ampleVertexCharacter a) i := by
  revert a b i
  decide

theorem ampleEdge_ratio_regular (a b : Fin 29) (i j : Fin 5) :
    0 ≤ chartCharacterPowers a (ampleEdgeCharacter b j - ampleVertexCharacter a) i := by
  revert a b i j
  decide

#print axioms ampleVertex_support
#print axioms ampleEdge_radical_certificate
#print axioms ampleEdge_ratio_regular

end Mumford.Cubic.Toric
