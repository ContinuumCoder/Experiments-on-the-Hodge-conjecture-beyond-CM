import MumfordUpstream.PairingPullback

/-! # The geometric permutations of the labelled pairing source -/

namespace Mumford.AllPowersPairings

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.SlotInvariants

noncomputable section

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable (B E : AbelianVariety) (n : ℕ)

private abbrev H := (halfProduct B E n).toOver
private abbrev P := (pairingSource B E n).toOver
private abbrev slot := Fin (n + 1)

private abbrev projection (k : slot n) (j : Fin 5) : H B E n ⟶ (auxiliaryFactor B E j).toOver :=
  factorProjection n (fun _ => auxiliaryProduct B E) k ≫ factorProjection 4 (auxiliaryFactor B E) j

private def reassembleAuxiliary (f : Fin 5 → slot n → slot n) (k : slot n) :
    H B E n ⟶ (auxiliaryProduct B E).toOver :=
  (finiteProductIsLimit 4 (auxiliaryFactor B E)).lift
    (Fan.mk (H B E n) fun j => projection B E n (f j k) j)

/-- Redistribute the five source factors independently among the half-slots. -/
def reassignHalf (f : Fin 5 → slot n → slot n) : H B E n ⟶ H B E n :=
  (finiteProductIsLimit n (fun _ => auxiliaryProduct B E)).lift
    (Fan.mk (H B E n) (reassembleAuxiliary B E n f))

theorem reassignHalf_projection (f : Fin 5 → slot n → slot n) (k : slot n) (j : Fin 5) :
    reassignHalf B E n f ≫ projection B E n k j = projection B E n (f j k) j := by
  have hk : reassignHalf B E n f ≫ factorProjection n (fun _ => auxiliaryProduct B E) k =
      reassembleAuxiliary B E n f k :=
    (finiteProductIsLimit n (fun _ => auxiliaryProduct B E)).fac _ (Discrete.mk k)
  have hj : reassembleAuxiliary B E n f k ≫ factorProjection 4 (auxiliaryFactor B E) j =
      projection B E n (f j k) j :=
    (finiteProductIsLimit 4 (auxiliaryFactor B E)).fac _ (Discrete.mk j)
  rw [← Category.assoc, hk, hj]

private theorem half_hom_ext (u v : H B E n ⟶ H B E n)
    (h : ∀ k j, u ≫ projection B E n k j = v ≫ projection B E n k j) : u = v := by
  apply (finiteProductIsLimit n (fun _ => auxiliaryProduct B E)).hom_ext
  intro k
  apply (finiteProductIsLimit 4 (auxiliaryFactor B E)).hom_ext
  intro j
  exact (Category.assoc _ _ _).trans ((h k.as j.as).trans (Category.assoc _ _ _).symm)

/-- Independent bijections in the five factors give an actual automorphism
of the half-product of the auxiliary abelian varieties. -/
def reassignHalfIso (σ : Fin 5 → Equiv.Perm (slot n)) : H B E n ≅ H B E n where
  hom := reassignHalf B E n fun j => σ j
  inv := reassignHalf B E n fun j => (σ j).symm
  hom_inv_id := half_hom_ext B E n _ _ fun k j => by
    rw [Category.assoc, reassignHalf_projection, reassignHalf_projection, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := half_hom_ext B E n _ _ fun k j => by
    rw [Category.assoc, reassignHalf_projection, reassignHalf_projection, Equiv.symm_apply_apply, Category.id_comp]

/-- Extend the three independent matchings by the identity on the two
elliptic factors. -/
def pairingIndexPerm (σ : SlotPerm (Fin 3) (slot n)) (j : Fin 5) : Equiv.Perm (slot n) :=
  if hj : (j : ℕ) < 3 then σ ⟨j, hj⟩ else Equiv.refl _

theorem pairingIndexPerm_apply (σ : SlotPerm (Fin 3) (slot n)) (j : Fin 5) (k : slot n) :
    pairingIndexPerm n σ j k = secondIndex σ j k := by
  by_cases h : (j : ℕ) < 3 <;> simp [pairingIndexPerm, secondIndex, h]

/-- Perform the matchings on the negative half of the actual auxiliary
product and keep the positive half fixed. -/
def pairingSourceReindex (σ : SlotPerm (Fin 3) (slot n)) : P B E n ≅ P B E n :=
  tensorIso (Iso.refl (H B E n)) (reassignHalfIso B E n (pairingIndexPerm n σ))

/-- Pulling back the same input divisor along the matched projection is
exactly pullback along the independent geometric slot permutations. -/
theorem pairingSourceReindex_selectedPair (σ : SlotPerm (Fin 3) (slot n)) (j : Fin 5) (k : slot n) :
    (pairingSourceReindex B E n σ).hom ≫ selectedPair B E n (fun _ => Equiv.refl _) j k =
      selectedPair B E n σ j k := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [pairingSourceReindex, tensorIso_hom, Iso.refl_hom, selectedPair, Category.assoc, lift_fst,
      tensorHom_fst_assoc, Category.id_comp]
  · have hid : secondIndex (fun _ => Equiv.refl (slot n)) j k = k := by
      by_cases h : (j : ℕ) < 3 <;> simp [secondIndex, h]
    simp only [pairingSourceReindex, tensorIso_hom, selectedPair, Category.assoc, lift_snd, hid, tensorHom_snd_assoc]
    change snd _ _ ≫ (reassignHalf B E n (fun j => pairingIndexPerm n σ j) ≫ projection B E n k j) =
      snd _ _ ≫ projection B E n (secondIndex σ j k) j
    rw [reassignHalf_projection, pairingIndexPerm_apply]

#print axioms pairingSourceReindex_selectedPair

end

end Mumford.AllPowersPairings
