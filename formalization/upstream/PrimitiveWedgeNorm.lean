import OAI.AlgebraicTopology.Kunneth.CovectorWedge
import OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential
import Mathlib.Logic.Equiv.Fintype

/-! The norm test for the normalized exterior product on a real basis. -/

namespace Mumford.Betti

open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev first {n : ℕ} (a : FormValue E n) (v : Fin (n + n) → E)
    (σ : Equiv.Perm (Fin (n + n))) := a (fun i => v (σ (Fin.castAdd n i)))

private abbrev second {n : ℕ} (a : FormValue E n) (v : Fin (n + n) → E)
    (σ : Equiv.Perm (Fin (n + n))) := a (fun i => v (σ (Fin.natAdd n i)))

/-- The literal factorial-normalized wedge evaluates to a positive
sum, times the common phase of the signed complementary coefficients. -/
theorem covectorWedge_eq_normSq_sum_of_signed_blocks (n : ℕ) (a b : FormValue E n)
    (v : Fin (n + n) → E) (ζ : ℂ)
    (h : ∀ σ : Equiv.Perm (Fin (n + n)), Equiv.Perm.sign σ • second b v σ =
      ζ * star (first a v σ)) :
    covectorWedge a b v = (((n.factorial : ℝ) * (n.factorial : ℝ))⁻¹) •
      (ζ * ((∑ σ : Equiv.Perm (Fin (n + n)), Complex.normSq (first a v σ) : ℝ) : ℂ)) := by
  rw [covectorWedge_apply]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change Equiv.Perm.sign σ • (first a v σ * second b v σ) = _
  calc
    _ = first a v σ * (Equiv.Perm.sign σ • second b v σ) :=
      (mul_smul_comm _ _ _).symm
    _ = _ := by
      rw [h, ← mul_assoc, mul_comm (first a v σ) ζ, mul_assoc]
      exact congrArg (ζ * ·) (Complex.mul_conj (first a v σ))

/-- Under that signed coefficient identity with nonzero phase,
vanishing of the top wedge on the basis forces the middle form to vanish. -/
theorem covector_eq_zero_of_wedge_zero_of_signed_blocks (n : ℕ)
    (a b : FormValue E n) (B : Module.Basis (Fin (n + n)) ℝ E) (ζ : ℂ) (hζ : ζ ≠ 0)
    (h : ∀ σ : Equiv.Perm (Fin (n + n)), Equiv.Perm.sign σ • second b B σ =
      ζ * star (first a B σ)) (hw : covectorWedge a b B = 0) : a = 0 := by
  let S : ℝ := ∑ σ : Equiv.Perm (Fin (n + n)), Complex.normSq (first a B σ)
  have hS : S = 0 := by
    have hb : (ζ * (S : ℂ)) = 0 := by
      have hz := (covectorWedge_eq_normSq_sum_of_signed_blocks n a b B ζ h).symm.trans hw
      exact (smul_eq_zero.mp hz).resolve_left (by positivity)
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hζ)
  have hσ (σ : Equiv.Perm (Fin (n + n))) : first a B σ = 0 := by
    apply Complex.normSq_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hS
      σ (Finset.mem_univ _)
  let : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  let e := exteriorCoordinateEquiv B n
  apply e.injective
  rw [map_zero]
  ext t
  let i := Set.powersetCard.ofFinEmbEquiv.symm t
  obtain ⟨σ, hσ'⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castAdd n : Fin n → Fin (n + n)) i (Fin.castAdd_injective n n) i.injective
  change exteriorCoordinateEquiv B n a t = 0
  rw [exteriorCoordinateEquiv_apply]
  have hv : B ∘ i = fun j => B (σ (Fin.castAdd n j)) := by
    funext j
    exact congrArg B (hσ' j).symm
  rw [hv]
  exact hσ σ

#print axioms covectorWedge_eq_normSq_sum_of_signed_blocks
#print axioms covector_eq_zero_of_wedge_zero_of_signed_blocks

end
end Mumford.Betti
