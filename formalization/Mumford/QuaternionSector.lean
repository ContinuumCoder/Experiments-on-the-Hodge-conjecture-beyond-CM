import Mumford.QuaternionTensor
import Mumford.QuaternionTriple

/-! # The four rational sectors of the three-standard tensor

After splitting the cubic labels, the two middle sectors are indexed
by a distinguished label. This comparison identifies semilinear
conjugation on the four sectors with the tensor of the three quaternion
generators on the split module.
-/

namespace Mumford.QuaternionSector

noncomputable section

open QuaternionTriple QuaternionTensor

def words : Fin 8 → Word := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
  ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

def wordEquiv : Fin 8 ≃ Word :=
  Equiv.ofBijective words ((Fintype.bijective_iff_injective_and_card words).2
    ⟨by decide, by simp⟩)

@[simp] theorem complement_words (i : Fin 8) : complement (words i) = words (Fin.rev i) := by
  revert i
  decide

variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L]
  [Algebra k K] [Algebra k E] [Algebra K E] [Algebra K L]

def sectorEntries (τ : Fin 3 → E →ₐ[K] L) (v : TensorModule K E) : Fin 8 → L :=
  ![algebraMap K L v.1, τ 0 v.2.1, τ 1 v.2.1, τ 2 v.2.1,
    τ 2 v.2.2.1, τ 1 v.2.2.1, τ 0 v.2.2.1, algebraMap K L v.2.2.2]

def sectorCoordinates (τ : Fin 3 → E →ₐ[K] L) (v : TensorModule K E) : Word → L :=
  sectorEntries τ v ∘ wordEquiv.symm

@[simp] theorem sectorCoordinates_words (τ : Fin 3 → E →ₐ[K] L) (v : TensorModule K E) (i : Fin 8) :
    sectorCoordinates τ v (words i) = sectorEntries τ v i := by
  change sectorEntries τ v (wordEquiv.symm (wordEquiv i)) = _
  rw [Equiv.symm_apply_apply]

theorem sectorCoordinates_injective (τ : Fin 3 → E →ₐ[K] L) :
    Function.Injective (sectorCoordinates τ) := by
  intro v w h
  have hi (i : Fin 8) := congrFun h (words i)
  simp only [sectorCoordinates_words] at hi
  exact Prod.ext ((algebraMap K L).injective (hi 0)) (Prod.ext ((τ 0).injective (hi 1))
    (Prod.ext ((τ 0).injective (hi 6)) ((algebraMap K L).injective (hi 7))))

def sectorCoordinateMap (τ : Fin 3 → E →ₐ[K] L) : TensorModule K E →ₗ[K] (Word → L) where
  toFun := sectorCoordinates τ
  map_add' v w := by
    funext x
    obtain ⟨i, hi⟩ := wordEquiv.surjective x
    have hword : words i = x := hi
    rw [← hword]
    simp only [Pi.add_apply, sectorCoordinates_words]
    fin_cases i <;> simp [sectorEntries]
  map_smul' a v := by
    funext x
    obtain ⟨i, hi⟩ := wordEquiv.surjective x
    have hword : words i = x := hi
    rw [← hword]
    simp only [Pi.smul_apply, sectorCoordinates_words, RingHom.id_apply]
    fin_cases i <;> simp [sectorEntries, Algebra.smul_def, AlgHom.commutes]

/-- The written sectors realize the tensor action of quaternion
conjugation over the field splitting all cubic labels. -/
theorem sectorCoordinates_conjugateTensor (τ : Fin 3 → E →ₐ[K] L)
    (g : K ≃ₐ[k] K) (s : E ≃ₐ[k] E) (t : L ≃+* L)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (ht : ∀ x : K, algebraMap K L (g x) = t (algebraMap K L x))
    (hτ : ∀ i x, τ i (s x) = t (τ i x))
    (b : E) (hb : b ≠ 0) (n : K)
    (hn : algebraMap K L n = τ 0 b * τ 1 b * τ 2 b) (v : TensorModule K E) :
    sectorCoordinates τ (conjugateTensor g s hs b n v) =
      (tensorMatrix (fun i => QuaternionSplit.secondGenerator (τ i b))).mulVec
        (fun x => t (sectorCoordinates τ v x)) := by
  funext x
  obtain ⟨i, hi⟩ := wordEquiv.surjective x
  have hword : words i = x := hi
  rw [← hword]
  rw [tensorSecondGenerator_mulVec]
  simp only [complement_words, sectorCoordinates_words, conjugateTensor_apply]
  have hnz (i : Fin 3) : τ i b ≠ 0 := (map_ne_zero (τ i)).2 hb
  fin_cases i <;>
    simp [sectorEntries, weight, words, Fin.prod_univ_three, Fin.rev, ht, hτ,
      AlgHom.commutes, hn] <;> field_simp [hnz] <;> simp

end

end Mumford.QuaternionSector
