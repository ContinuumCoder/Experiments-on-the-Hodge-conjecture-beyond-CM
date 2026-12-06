import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Basis.SMul
import Mumford.ProjectiveTopVolume

/-! # The vertical and horizontal generators of absolute four-forms -/

namespace Mumford.ProjectiveSimplePoleBasis

open Set.powersetCard ProjectiveTopVolume ProjectiveExteriorContraction

noncomputable section

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Exterior multiplication on the left by a fixed one-form. -/
def wedgeBase (δ : M) : ⋀[A]^3 M →ₗ[A] ⋀[A]^4 M :=
  exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti A 4).curryLeft δ)

theorem wedgeBase_apply (δ : M) (w : Fin 3 → M) :
    wedgeBase δ (exteriorPower.ιMulti A 3 w) = exteriorPower.ιMulti A 4 (Fin.cons δ w) := by
  rw [wedgeBase, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.curryLeft_apply_apply]
  rfl

private def omitted (j : Fin 5) : Set.powersetCard (Fin 5) 4 := ofFinEmbEquiv (Fin.succAboveOrderEmb j)

private theorem omitted_membership (j k : Fin 5) : k ∈ omitted j ↔ k ≠ j := by
  change k ∈ ofFinEmbEquiv (Fin.succAboveOrderEmb j) ↔ _
  rw [mem_ofFinEmbEquiv_iff_mem_range]
  exact Fin.exists_succAbove_eq_iff

private def omittedIndex : Fin 5 ≃ Set.powersetCard (Fin 5) 4 :=
  Equiv.ofBijective omitted ⟨by
    intro j k h
    by_contra hn
    have hm := (omitted_membership k j).mpr hn
    rw [← h] at hm
    exact (omitted_membership j j).mp hm rfl, by
    intro s
    have hcard : s.valᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, s.property]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    refine ⟨j, Subtype.ext ?_⟩
    ext k
    change k ∈ omitted j ↔ k ∈ s.val
    rw [omitted_membership]
    have hm : k ∉ s.val ↔ k = j := by rw [← Finset.mem_compl, hj, Finset.mem_singleton]
    exact (not_congr hm).symm.trans (not_not)⟩

private def exteriorBasisInOrder (b : Module.Basis (Fin 5) A M) : Module.Basis (Fin 5) A (⋀[A]^4 M) :=
  (b.exteriorPower 4).reindex omittedIndex.symm

private theorem exteriorBasisInOrder_apply (b : Module.Basis (Fin 5) A M) (j : Fin 5) :
    exteriorBasisInOrder b j = exteriorPower.ιMulti A 4 (b ∘ j.succAbove) := by
  rw [exteriorBasisInOrder, Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply]
  change exteriorPower.ιMulti_family A 4 b (ofFinEmbEquiv (Fin.succAboveOrderEmb j)) = _
  simp only [exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
  rfl

private def minusOneUnit (A : Type*) [CommRing A] : Aˣ := ⟨-1, -1, by simp, by simp⟩

private def volumeSigns (i : Fin 5) : Fin 5 → Aˣ :=
  Fin.cons (minusOneUnit A ^ i.val) (fun j => minusOneUnit A ^ (i.val + j.val))

/-- The oriented vertical top form and the four horizontal contractions
give a basis once the differential basis is ordered with the base first. -/
def simplePoleBasis (b : Module.Basis (Fin 5) A M) (i : Fin 5) : Module.Basis (Fin 5) A (⋀[A]^4 M) :=
  (exteriorBasisInOrder b).unitsSMul (volumeSigns i)

variable (R : Type*) [CommRing R] [Algebra R A]

theorem simplePoleBasis_top (b : Module.Basis (Fin 5) A Ω[A⁄R]) (x : Fin 5 → A) (i : Fin 5)
    (hb : ∀ j : Fin 4, b j.succ = KaehlerDifferential.D R A (x (i.succAbove j))) :
    simplePoleBasis b i 0 = coordinateTopForm R x i := by
  rw [simplePoleBasis, Module.Basis.unitsSMul_apply, exteriorBasisInOrder_apply, coordinateTopForm]
  have h : b ∘ (0 : Fin 5).succAbove = fun p => KaehlerDifferential.D R A (x (i.succAbove p)) :=
    funext hb
  rw [h]
  let v := exteriorPower.ιMulti A 4 (fun p => KaehlerDifferential.D R A (x (i.succAbove p)))
  change (↑(minusOneUnit A ^ i.val) : A) • v = (-1 : A) ^ i.val • v
  simp only [Units.val_pow_eq_pow_val, minusOneUnit]

private theorem contraction_column (x : Fin 5 → A) (i : Fin 5) (j : Fin 4) :
    coordinateContraction R x (Pi.single (i.succAbove j) 1) i =
      ((-1 : A) ^ (i.val + j.val)) • exteriorPower.ιMulti A 3
        (fun p => KaehlerDifferential.D R A (x (i.succAbove (j.succAbove p)))) := by
  rw [coordinateContraction, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    have h : i.succAbove l ≠ i.succAbove j := Fin.succAbove_right_injective.ne_iff.mpr hl
    simp [Pi.single_eq_of_ne h]
  · simp

theorem simplePoleBasis_other (b : Module.Basis (Fin 5) A Ω[A⁄R]) (x : Fin 5 → A) (i : Fin 5)
    (hb : ∀ j : Fin 4, b j.succ = KaehlerDifferential.D R A (x (i.succAbove j))) (j : Fin 4) :
    simplePoleBasis b i j.succ =
      wedgeBase (b 0) (coordinateContraction R x (Pi.single (i.succAbove j) 1) i) := by
  rw [simplePoleBasis, Module.Basis.unitsSMul_apply, exteriorBasisInOrder_apply, contraction_column,
    map_smul, wedgeBase_apply]
  have h : b ∘ j.succ.succAbove =
      Fin.cons (b 0) (fun p => KaehlerDifferential.D R A (x (i.succAbove (j.succAbove p)))) := by
    funext p
    refine Fin.cases ?_ (fun q => ?_) p
    · simp
    · simpa only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ] using hb (j.succAbove q)
  rw [h]
  let v := exteriorPower.ιMulti A 4
    (Fin.cons (b 0) (fun p => KaehlerDifferential.D R A (x (i.succAbove (j.succAbove p)))))
  change (↑(minusOneUnit A ^ (i.val + j.val)) : A) • v = (-1 : A) ^ (i.val + j.val) • v
  simp only [Units.val_pow_eq_pow_val, minusOneUnit]

#print axioms simplePoleBasis_top
#print axioms simplePoleBasis_other

end

end Mumford.ProjectiveSimplePoleBasis
