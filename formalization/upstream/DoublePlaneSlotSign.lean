import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct

/-! Signs of double-plane swaps on an ordered subset of a paired basis. -/

namespace MumfordUpstream.MiddleDegreeShuffle

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

private def planeSignPerm {n : ℕ} (D : Finset (Fin n)) (i : Fin n) :
    Equiv.Perm (Fin 2) :=
  if i ∈ D then Equiv.swap 0 1 else 1

/-- Swap the two real coordinates in each of the selected complex planes. -/
def flipDoublePlanes {n : ℕ} (D : Finset (Fin n)) : Equiv.Perm (Fin (n+n)) :=
  (pairedIndex n).permCongr (Equiv.prodCongrLeft (planeSignPerm D))

theorem flipDoublePlanes_apply {n : ℕ} (D : Finset (Fin n)) (i : Fin n) (u : Fin 2) :
    flipDoublePlanes D (pairedIndex n (u,i)) = pairedIndex n (planeSignPerm D i u,i) := by
  simp [flipDoublePlanes]

theorem flipDoublePlanes_sign {n : ℕ} (D : Finset (Fin n)) :
    (flipDoublePlanes D).sign = (-1 : ℤˣ) ^ D.card := by
  rw [flipDoublePlanes, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft]
  have h (i : Fin n) : (planeSignPerm D i).sign = if i ∈ D then (-1 : ℤˣ) else 1 := by
    by_cases hi : i ∈ D <;>
      simp [planeSignPerm, hi, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp_rw [h]
  rw [← Finset.prod_filter]
  simp

private theorem allFlipPlanes_mem {n : ℕ} (D : Finset (Fin n)) (s : Finset (Fin (n+n)))
    (hs : ∀ i ∈ D, ∀ u : Fin 2, pairedIndex n (u,i) ∈ s)
    (j : Fin (n+n)) : flipDoublePlanes D j ∈ s ↔ j ∈ s := by
  obtain ⟨⟨u,i⟩, rfl⟩ := (pairedIndex n).surjective j
  rw [flipDoublePlanes_apply]
  by_cases hi : i ∈ D
  · simp only [hs i hi]
  · simp [planeSignPerm, hi]

/-- The sign is unchanged when the double-plane permutation is
viewed only on the slots supporting it. -/
theorem flipDoublePlanes_subtype_sign {n m : ℕ} (D : Finset (Fin n))
    (s : Finset (Fin (n+n))) (hm : s.card = m)
    (hs : ∀ i ∈ D, ∀ u : Fin 2, pairedIndex n (u,i) ∈ s) :
    ((s.orderIsoOfFin hm).toEquiv.symm.permCongr
      (Equiv.Perm.subtypePerm (flipDoublePlanes D) (allFlipPlanes_mem D s hs))).sign =
        (-1 : ℤˣ) ^ D.card := by
  rw [Equiv.Perm.sign_permCongr]
  have hmoved (j : Fin (n+n)) (hj : flipDoublePlanes D j ≠ j) : j ∈ s := by
    obtain ⟨⟨u,i⟩, rfl⟩ := (pairedIndex n).surjective j
    by_cases hi : i ∈ D
    · exact hs i hi u
    · exfalso
      exact hj (by simp [flipDoublePlanes_apply, planeSignPerm, hi])
  have hsign := (Equiv.Perm.sign_subtypePerm (flipDoublePlanes D) (allFlipPlanes_mem D s hs) hmoved).trans
    (flipDoublePlanes_sign D)
  change @Equiv.Perm.sign (↥s) _ (Finset.Subtype.fintype s)
    (Equiv.Perm.subtypePerm (flipDoublePlanes D) (allFlipPlanes_mem D s hs)) = _
  rw [show Finset.Subtype.fintype s = Subtype.fintype (Membership.mem s) from Subsingleton.elim _ _]
  exact hsign

theorem flipDoublePlanes_apply_even_of_mem {n : ℕ} (D : Finset (Fin n)) {j : Fin n}
    (hj : j ∈ D) : flipDoublePlanes D (pairedIndex n (0,j)) = pairedIndex n (1,j) := by
  rw [flipDoublePlanes_apply]
  simp [planeSignPerm, hj]

theorem flipDoublePlanes_apply_odd_of_mem {n : ℕ} (D : Finset (Fin n)) {j : Fin n}
    (hj : j ∈ D) : flipDoublePlanes D (pairedIndex n (1,j)) = pairedIndex n (0,j) := by
  rw [flipDoublePlanes_apply]
  simp [planeSignPerm, hj]

theorem flipDoublePlanes_apply_of_notMem {n : ℕ} (D : Finset (Fin n)) {j : Fin n}
    (hj : j ∉ D) (i : Fin 2) : flipDoublePlanes D (pairedIndex n (i,j)) = pairedIndex n (i,j) := by
  rw [flipDoublePlanes_apply]
  simp [planeSignPerm, hj]

#print axioms flipDoublePlanes_subtype_sign

end
end MumfordUpstream.MiddleDegreeShuffle
