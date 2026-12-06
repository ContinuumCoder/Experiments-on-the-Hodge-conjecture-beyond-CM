import MumfordUpstream.PairingClassReindex

/-! # Composing the slot permutations with the geometric cycle kernel -/

namespace Mumford.GeometricCorrespondences.Correspondence

open CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {X Y : Variety} {p q : ℕ}

/-- Changing the source projection by an isomorphism gives a geometric
product presentation with the same cycle, target projection, and degree. -/
def reindexSource (Γ : Correspondence X Y p q) (ρ : X.toOver ≅ X.toOver) : Correspondence X Y p q where
  __ := Γ
  first := Γ.first ≫ ρ.hom
  isProduct := by
    let L (s : BinaryFan X.toOver Y.toOver) := Γ.isProduct.lift (BinaryFan.mk (s.fst ≫ ρ.inv) s.snd)
    have hleft (s : BinaryFan X.toOver Y.toOver) : L s ≫ Γ.first = s.fst ≫ ρ.inv :=
      Γ.isProduct.fac _ ⟨WalkingPair.left⟩
    have hright (s : BinaryFan X.toOver Y.toOver) : L s ≫ Γ.second = s.snd :=
      Γ.isProduct.fac _ ⟨WalkingPair.right⟩
    refine BinaryFan.isLimitMk L ?_ hright ?_
    · intro s
      rw [← Category.assoc, hleft, Category.assoc, ρ.inv_hom_id]
      exact Category.comp_id s.fst
    · intro s m h₁ h₂
      apply BinaryFan.IsLimit.hom_ext Γ.isProduct
      · rw [BinaryFan.mk_fst, hleft, ← h₁, Category.assoc, Category.assoc, ρ.hom_inv_id, Category.comp_id]
      · exact h₂.trans (hright s).symm

/-- Precomposing by a source isomorphism uses the original algebraic
kernel, with no new hypothesis about its Betti pushforward. -/
theorem actionWithCoefficients_reindexSource (K : Type*) [Field K] [Algebra ℚ K]
    (Γ : Correspondence X Y p q) (ρ : X.toOver ≅ X.toOver)
    (D : K ⊗[ℚ] RationalDimensionCycle Γ.product Γ.codimension) :
    (Γ.reindexSource ρ).actionWithCoefficients K D =
      (Γ.actionWithCoefficients K D).comp ((evenPullback ρ.hom p).baseChange K) := by
  simp only [actionWithCoefficients, reindexSource, coefficientEvenPullback_comp, LinearMap.comp_assoc]

#print axioms actionWithCoefficients_reindexSource

end

end Mumford.GeometricCorrespondences.Correspondence

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction Mumford.SlotInvariants
open scoped TensorProduct

/-- Acting on the crossed class with the same kernel is acting on the
unmatched class after reindexing the source projection. -/
theorem pairingClass_action_reindex (K : Type*) [Field K] [Algebra ℚ K] (B E : AbelianVariety)
    (n : ℕ) (σ : SlotPerm (Fin 3) (Fin (n + 1))) {Y : Variety} (q : ℕ)
    (Γ : Correspondence (pairingSource B E n).variety Y (5 * (n + 1)) q)
    (Z : K ⊗[ℚ] RationalDimensionCycle Γ.product Γ.codimension)
    (D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1) :
    (Γ.reindexSource (pairingSourceReindex B E n σ)).actionWithCoefficients K Z
      (pairingClass K B E n (fun _ => Equiv.refl _) D) =
    Γ.actionWithCoefficients K Z (pairingClass K B E n σ D) := by
  rw [Correspondence.actionWithCoefficients_reindexSource, LinearMap.comp_apply, pairingClass_reindex]

#print axioms pairingClass_action_reindex

end Mumford.AllPowersPairings
