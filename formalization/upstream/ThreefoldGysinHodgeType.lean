import MumfordUpstream.ProjectiveGysinAdjunction
import OAI.Analysis.HodgeTheory.Decomposition.Constructions
import Mathlib.Algebra.DirectSum.Decomposition

/-! The Gysin map of a projective threefold into a projective fourfold
raises both Hodge indices by one. -/

namespace Mumford.Betti

open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleOrthogonality.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.Decomposition.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 4500000

private theorem projectivePairing_zero_of_hodgePieces (X : Variety) (p q : ℕ)
    (hX : p+q = 2*X.complexDimension) (i : Bidegree p) (j : Bidegree q)
    (h : i.val.1+j.val.1 ≠ i.val.2+j.val.2)
    (a : X.complexCohomology p) (b : X.complexCohomology q)
    (ha : a ∈ hodgePiece X.presentation p i) (hb : b ∈ hodgePiece X.presentation q j) :
    projectiveComplexPairing X p q hX a b = 0 := by
  rcases i with ⟨⟨r,s⟩,hr⟩
  rcases j with ⟨⟨u,v⟩,hu⟩
  change r+s = p at hr
  change u+v = q at hu
  subst p
  subst q
  change a ∈ X.presentation.pureBettiSubspace r s at ha
  change b ∈ X.presentation.pureBettiSubspace u v at hb
  rw [IntegralPieces.CM.Abelian.integralPresentation_pureBettiSubspace] at ha hb
  exact projectivePairing_zero_of_pure X r s u v hX h a b ha hb

private theorem projectivePullback_mem_hodgePiece {X Y : Variety} (f : X.toOver ⟶ Y.toOver)
    (n : ℕ) (i : Bidegree n) (a : Y.complexCohomology n)
    (ha : a ∈ hodgePiece Y.presentation n i) :
    X.complexBettiPullback f n a ∈ hodgePiece X.presentation n i := by
  rcases i with ⟨⟨p,q⟩,hpq⟩
  change p+q = n at hpq
  subst n
  change a ∈ Y.presentation.pureBettiSubspace p q at ha
  change X.complexBettiPullback f (p+q) a ∈ X.presentation.pureBettiSubspace p q
  rw [IntegralPieces.CM.Abelian.integralPresentation_pureBettiSubspace] at ha ⊢
  exact X.complexBettiPullback_mem_pureBettiSubspace f p q ha

private theorem exists_hodgePieces_sum (X : Variety) (n : ℕ) (x : X.complexCohomology n) :
    ∃ a : Bidegree n → X.complexCohomology n,
      (∀ i, a i ∈ hodgePiece X.presentation n i) ∧ (∑ i, a i) = x := by
  classical
  let H := hodgePiece X.presentation n
  let : DirectSum.Decomposition H := (hodge_decomposition_and_filtration X.presentation n).1.chooseDecomposition
  let b := DirectSum.decompose H x
  refine ⟨fun i => (b i).val,fun i => (b i).property,?_⟩
  rw [← DirectSum.sum_support_decompose H x]
  symm
  exact Finset.sum_subset (Finset.subset_univ b.support) (fun i _ hi => by
    rw [DFinsupp.notMem_support_iff.mp hi]
    rfl)

private theorem complementary_iff_swap (i j : Bidegree 4) :
    i.val.1+j.val.1 = i.val.2+j.val.2 ↔ j = swapBidegree i := by
  constructor
  · intro h
    apply Subtype.ext
    apply Prod.ext <;> have hi := i.property <;> have hj := j.property
    · change j.val.1 = i.val.2
      omega
    · change j.val.2 = i.val.1
      omega
  · rintro rfl
    change i.val.1+i.val.2 = i.val.2+i.val.1
    omega

private theorem swap_injective {i j : Bidegree 4} (h : swapBidegree i = swapBidegree j) : i = j := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun k : Bidegree 4 => k.val.2) h
  · exact congrArg (fun k : Bidegree 4 => k.val.1) h

private theorem hodgePiece_of_complementary_tests (Y : Variety) (hY : 4+4 = 2*Y.complexDimension)
    (i : Bidegree 4) (a : Y.complexCohomology 4)
    (ha : ∀ j ≠ swapBidegree i, ∀ b ∈ hodgePiece Y.presentation 4 j,
      projectiveComplexPairing Y 4 4 hY a b = 0) :
    a ∈ hodgePiece Y.presentation 4 i := by
  classical
  let P := projectiveComplexPairing Y 4 4 hY
  obtain ⟨a₀,ha₀,hSum⟩ := exists_hodgePieces_sum Y 4 a
  have hOff (j : Bidegree 4) (hj : j ≠ i) : a₀ j = 0 := by
    apply projectiveComplexPairing_left_nondegenerate Y 4 4 hY (a₀ j)
    intro b
    obtain ⟨b₀,hb₀,hbSum⟩ := exists_hodgePieces_sum Y 4 b
    rw [← hbSum,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hSwap : k = swapBidegree j
    · have hV : P a (b₀ k) = P (a₀ j) (b₀ k) := by
        rw [← hSum,map_sum,LinearMap.sum_apply]
        apply Finset.sum_eq_single j
        · intro t _ ht
          apply projectivePairing_zero_of_hodgePieces Y 4 4 hY t k _ _ _ (ha₀ t) (hb₀ k)
          intro hh
          apply ht
          exact swap_injective (((complementary_iff_swap t k).mp hh).symm.trans hSwap)
        · simp
      rw [← hV]
      apply ha k _ (b₀ k) (hb₀ k)
      exact fun h => hj (swap_injective (hSwap.symm.trans h))
    · exact projectivePairing_zero_of_hodgePieces Y 4 4 hY j k
        (fun h => hSwap ((complementary_iff_swap j k).mp h)) _ _ (ha₀ j) (hb₀ k)
  rw [← hSum,Finset.sum_eq_single i _ (by simp)]
  · exact ha₀ i
  · exact fun j _ hj => hOff j hj

def raiseBidegree (i : Bidegree 2) : Bidegree 4 :=
  ⟨(i.val.1+1,i.val.2+1),by have hi := i.property; omega⟩

theorem degreeTwo_threefold_Gysin_mem_hodgePiece {X Y : Variety}
    (f : X.toOver ⟶ Y.toOver) (hf : IsProper f.left)
    (hX : X.complexDimension = 3) (hY : Y.complexDimension = 4)
    (i : Bidegree 2) (a : X.complexCohomology 2) (ha : a ∈ hodgePiece X.presentation 2 i) :
    scalarExtendedPushforward f 2 4 4 (by rw [hX]) (by rw [hY]) a ∈
      hodgePiece Y.presentation 4 (raiseBidegree i) := by
  apply hodgePiece_of_complementary_tests Y (by rw [hY])
  intro j hj b hb
  rw [projectiveComplexPairing_scalarExtendedEvenPushforward f hf 1 2 4 (by rw [hX]) (by rw [hY])]
  refine projectivePairing_zero_of_hodgePieces X 2 4 (by rw [hX]) i j ?_ _ _ ha
    (projectivePullback_mem_hodgePiece f 4 j b hb)
  intro hEq
  apply hj
  apply (complementary_iff_swap (raiseBidegree i) j).mp
  change (i.val.1+1)+j.val.1 = (i.val.2+1)+j.val.2
  omega

#print axioms degreeTwo_threefold_Gysin_mem_hodgePiece

end
end Mumford.Betti
