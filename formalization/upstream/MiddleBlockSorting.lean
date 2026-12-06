import MumfordUpstream.PrimitiveWedgeNorm
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic

/-! Signed middle block identities are invariant under ordering within the two blocks. -/

namespace Mumford.Betti

open OAI.Analysis.DifferentialForms.Manifold.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def leftBlock {n : ℕ} (σ : Equiv.Perm (Fin (n+n))) : Fin n → Fin (n+n) :=
  fun i => σ (Fin.castAdd n i)
def rightBlock {n : ℕ} (σ : Equiv.Perm (Fin (n+n))) : Fin n → Fin (n+n) :=
  fun i => σ (Fin.natAdd n i)

private theorem leftBlock_inj {n : ℕ} (σ : Equiv.Perm (Fin (n+n))) :
    Function.Injective (leftBlock σ) := σ.injective.comp (Fin.castAdd_injective n n)
private theorem rightBlock_inj {n : ℕ} (σ : Equiv.Perm (Fin (n+n))) :
    Function.Injective (rightBlock σ) := σ.injective.comp (Fin.natAdd_injective n n)

private def finImageEquiv {n d : ℕ} (f : Fin n → Fin d) (hf : Function.Injective f) :
    Fin n ≃ (Finset.univ.image f : Finset (Fin d)) :=
  Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun j => by
      obtain ⟨i,_,h⟩ := Finset.mem_image.mp j.property
      exact ⟨i,Subtype.ext h⟩⟩

private theorem image_card {n d : ℕ} (f : Fin n → Fin d) (hf : Function.Injective f) :
    (Finset.univ.image f).card = n := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private def orderBlock {n d : ℕ} (f : Fin n → Fin d) (hf : Function.Injective f) :
    Equiv.Perm (Fin n) :=
  ((Finset.univ.image f).orderIsoOfFin (image_card f hf)).toEquiv.trans (finImageEquiv f hf).symm

private theorem orderBlock_ordered {n d : ℕ} (f : Fin n → Fin d) (hf : Function.Injective f) :
    StrictMono (f ∘ orderBlock f hf) := by
  have he : f ∘ orderBlock f hf = ((Finset.univ.image f).orderEmbOfFin (image_card f hf) : Fin n → Fin d) := by
    funext i
    exact congrArg Subtype.val ((finImageEquiv f hf).apply_symm_apply
      ((Finset.univ.image f).orderIsoOfFin (image_card f hf) i))
  rw [he]
  exact (Finset.orderEmbOfFin _ _).strictMono

private def permuteInside {n : ℕ} (l r : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+n)) :=
  (finSumFinEquiv (m := n) (n := n)).permCongr (Equiv.sumCongr l r)

private theorem permuteInside_left {n : ℕ} (l r : Equiv.Perm (Fin n)) (i : Fin n) :
    permuteInside l r (Fin.castAdd n i) = Fin.castAdd n (l i) := by
  change permuteInside l r (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (l i))
  simp [permuteInside]

private theorem permuteInside_right {n : ℕ} (l r : Equiv.Perm (Fin n)) (i : Fin n) :
    permuteInside l r (Fin.natAdd n i) = Fin.natAdd n (r i) := by
  let e := finSumFinEquiv (m := n) (n := n)
  change e (Equiv.sumCongr l r (e.symm (e (Sum.inr i)))) = e (Sum.inr (r i))
  rw [Equiv.symm_apply_apply]
  rfl

/-- Sorting each block separately preserves the asserted signed
identity, since an internal sign occurs twice. -/
theorem signedBlocks_of_increasingBlocks (n : ℕ) (a b : FormValue E n)
    (v : Fin (n+n) → E) (ζ : ℂ)
    (h : ∀ σ : Equiv.Perm (Fin (n+n)),
      StrictMono (leftBlock σ) → StrictMono (rightBlock σ) →
      σ.sign • b (v ∘ rightBlock σ) = ζ * star (a (v ∘ leftBlock σ))) :
    ∀ σ : Equiv.Perm (Fin (n+n)),
      σ.sign • b (v ∘ rightBlock σ) = ζ * star (a (v ∘ leftBlock σ)) := by
  intro σ
  let l := orderBlock (leftBlock σ) (leftBlock_inj σ)
  let r := orderBlock (rightBlock σ) (rightBlock_inj σ)
  let τ := permuteInside l r
  let π := σ * τ
  have hL : leftBlock π = leftBlock σ ∘ l := by
    funext i
    change σ (τ (Fin.castAdd n i)) = _
    rw [show τ (Fin.castAdd n i) = Fin.castAdd n (l i) from permuteInside_left l r i]
    rfl
  have hR : rightBlock π = rightBlock σ ∘ r := by
    funext i
    change σ (τ (Fin.natAdd n i)) = _
    rw [show τ (Fin.natAdd n i) = Fin.natAdd n (r i) from permuteInside_right l r i]
    rfl
  have hπ := h π (hL.symm ▸ orderBlock_ordered (leftBlock σ) (leftBlock_inj σ))
    (hR.symm ▸ orderBlock_ordered (rightBlock σ) (rightBlock_inj σ))
  have hπsign : π.sign = σ.sign * (l.sign * r.sign) := by
    simp [π, τ, permuteInside, Equiv.Perm.sign_mul]
  have ha : a (v ∘ (leftBlock σ ∘ l)) = l.sign • a (v ∘ leftBlock σ) :=
    a.map_perm (v ∘ leftBlock σ) l
  have hb : b (v ∘ (rightBlock σ ∘ r)) = r.sign • b (v ∘ rightBlock σ) :=
    b.map_perm (v ∘ rightBlock σ) r
  rw [hL, hR, ha, hb, hπsign] at hπ
  rw [smul_smul] at hπ
  simp only [mul_assoc, Int.units_mul_self, mul_one] at hπ
  rcases Int.units_eq_one_or l.sign with hl | hl
  · simpa only [hl, mul_one, one_smul] using hπ
  · have hn (u : ℤˣ) (z : ℂ) : (-u) • z = -(u • z) := by
      simp only [Units.smul_def, Units.val_neg, neg_zsmul]
    have hm (z : ℂ) : (-1 : ℤˣ) • z = -z := by simpa using hn 1 z
    apply neg_injective
    simpa only [hl, mul_neg, mul_one, hn, hm, one_smul, star_neg] using hπ

#print axioms signedBlocks_of_increasingBlocks

end
end Mumford.Betti
