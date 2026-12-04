import MumfordUpstream.PairingClassReindex

/-! # The pairing source as a product of independent squares -/

namespace Mumford.AllPowersPairings

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.AbelianProducts Mumford.SlotInvariants
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable (B E : AbelianVariety) (n : ℕ)

private abbrev pair (j : Fin 5) := abelianProduct (auxiliaryFactor B E j) (auxiliaryFactor B E j)
private abbrev row (j : Fin 5) := finiteProduct n fun _ => pair B E j

/-- For each of the five labels take one square for every positive slot. -/
def independentPairingProduct : AbelianVariety := finiteProduct 4 (row B E n)

/-- Its projection to the square at a given label and slot. -/
def independentPairProjection (j : Fin 5) (k : Fin (n + 1)) :
    (independentPairingProduct B E n).toOver ⟶ (pair B E j).toOver :=
  factorProjection 4 (row B E n) j ≫ factorProjection n (fun _ => pair B E j) k

private abbrev source := (pairingSource B E n).toOver
private abbrev target := (independentPairingProduct B E n).toOver

private def gatherRow (j : Fin 5) : source B E n ⟶ (row B E n j).toOver :=
  (finiteProductIsLimit n (fun _ => pair B E j)).lift
    (Fan.mk (source B E n) fun k => selectedPair B E n (fun _ => Equiv.refl _) j k)

private def gather : source B E n ⟶ target B E n :=
  (finiteProductIsLimit 4 (row B E n)).lift (Fan.mk (source B E n) (gatherRow B E n))

private theorem gather_proj (j : Fin 5) (k : Fin (n + 1)) :
    gather B E n ≫ independentPairProjection B E n j k = selectedPair B E n (fun _ => Equiv.refl _) j k := by
  have hj : gather B E n ≫ factorProjection 4 (row B E n) j = gatherRow B E n j :=
    (finiteProductIsLimit 4 (row B E n)).fac _ (Discrete.mk j)
  have hk : gatherRow B E n j ≫ factorProjection n (fun _ => pair B E j) k =
      selectedPair B E n (fun _ => Equiv.refl _) j k :=
    (finiteProductIsLimit n (fun _ => pair B E j)).fac _ (Discrete.mk k)
  rw [independentPairProjection, ← Category.assoc, hj, hk]

private def pairSide (negative : Bool) (j : Fin 5) : (pair B E j).toOver ⟶ (auxiliaryFactor B E j).toOver :=
  if negative then snd _ _ else fst _ _

private def regroupSlot (negative : Bool) (k : Fin (n + 1)) :
    target B E n ⟶ (auxiliaryProduct B E).toOver :=
  (finiteProductIsLimit 4 (auxiliaryFactor B E)).lift
    (Fan.mk (target B E n) fun j => independentPairProjection B E n j k ≫ pairSide B E negative j)

private def regroupHalf (negative : Bool) : target B E n ⟶ (halfProduct B E n).toOver :=
  (finiteProductIsLimit n (fun _ => auxiliaryProduct B E)).lift
    (Fan.mk (target B E n) (regroupSlot B E n negative))

private def regroup : target B E n ⟶ source B E n :=
  lift (regroupHalf B E n false) (regroupHalf B E n true)

private abbrev halfProjection (k : Fin (n + 1)) (j : Fin 5) :=
  factorProjection n (fun _ => auxiliaryProduct B E) k ≫ factorProjection 4 (auxiliaryFactor B E) j

private theorem regroupHalf_proj (negative : Bool) (k : Fin (n + 1)) (j : Fin 5) :
    regroupHalf B E n negative ≫ halfProjection B E n k j =
      independentPairProjection B E n j k ≫ pairSide B E negative j := by
  have hk : regroupHalf B E n negative ≫ factorProjection n (fun _ => auxiliaryProduct B E) k =
      regroupSlot B E n negative k :=
    (finiteProductIsLimit n (fun _ => auxiliaryProduct B E)).fac _ (Discrete.mk k)
  have hj : regroupSlot B E n negative k ≫ factorProjection 4 (auxiliaryFactor B E) j =
      independentPairProjection B E n j k ≫ pairSide B E negative j :=
    (finiteProductIsLimit 4 (auxiliaryFactor B E)).fac _ (Discrete.mk j)
  rw [← Category.assoc, hk, hj]

private theorem identitySecondIndex (j : Fin 5) (k : Fin (n + 1)) :
    secondIndex (fun _ => Equiv.refl _) j k = k := by
  by_cases h : (j : ℕ) < 3 <;> simp [secondIndex, h]

private theorem selectedPair_side (negative : Bool) (j : Fin 5) (k : Fin (n + 1)) :
    selectedPair B E n (fun _ => Equiv.refl _) j k ≫ pairSide B E negative j =
      (if negative then snd _ _ else fst _ _) ≫ halfProjection B E n k j := by
  cases negative <;> simp [selectedPair, pairSide, identitySecondIndex, halfProjection, halfProduct]

private theorem regroup_selectedPair (j : Fin 5) (k : Fin (n + 1)) :
    regroup B E n ≫ selectedPair B E n (fun _ => Equiv.refl _) j k =
      independentPairProjection B E n j k := by
  apply CartesianMonoidalCategory.hom_ext
  · change (_ ≫ _) ≫ pairSide B E false j = _
    rw [Category.assoc, selectedPair_side]
    let H := (halfProduct B E n).toOver
    change regroup B E n ≫ (fst H H ≫ halfProjection B E n k j) = _
    have hf : regroup B E n ≫ fst H H = regroupHalf B E n false := lift_fst _ _
    rw [← Category.assoc, hf]
    exact regroupHalf_proj B E n false k j
  · change (_ ≫ _) ≫ pairSide B E true j = _
    rw [Category.assoc, selectedPair_side]
    let H := (halfProduct B E n).toOver
    change regroup B E n ≫ (snd H H ≫ halfProjection B E n k j) = _
    have hf : regroup B E n ≫ snd H H = regroupHalf B E n true := lift_snd _ _
    rw [← Category.assoc, hf]
    exact regroupHalf_proj B E n true k j

private theorem gather_regroup : gather B E n ≫ regroup B E n = 𝟙 _ := by
  have h (negative : Bool) : gather B E n ≫ regroupHalf B E n negative =
      (if negative then snd _ _ else fst _ _) := by
    apply (finiteProductIsLimit n (fun _ => auxiliaryProduct B E)).hom_ext
    intro k
    apply (finiteProductIsLimit 4 (auxiliaryFactor B E)).hom_ext
    intro j
    change ((gather B E n ≫ regroupHalf B E n negative) ≫ factorProjection n (fun _ => auxiliaryProduct B E) k.as)
        ≫ factorProjection 4 (auxiliaryFactor B E) j.as = _
    simp only [Category.assoc]
    change gather B E n ≫ (regroupHalf B E n negative ≫ halfProjection B E n k.as j.as) = _
    rw [regroupHalf_proj, ← Category.assoc, gather_proj, selectedPair_side] <;> rfl
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, regroup, lift_fst, Category.id_comp]
    exact h false
  · simp only [Category.assoc, regroup, lift_snd, Category.id_comp]
    exact h true

private theorem regroup_gather : regroup B E n ≫ gather B E n = 𝟙 _ := by
  apply (finiteProductIsLimit 4 (row B E n)).hom_ext
  intro j
  apply (finiteProductIsLimit n (fun _ => pair B E j.as)).hom_ext
  intro k
  change (regroup B E n ≫ gather B E n) ≫ independentPairProjection B E n j.as k.as =
    𝟙 _ ≫ independentPairProjection B E n j.as k.as
  rw [Category.assoc, gather_proj, regroup_selectedPair, Category.id_comp]

/-- The nested geometric product is isomorphic to the product of all its
independently paired squares, with no restriction on the number of slots. -/
def independentPairingIso : source B E n ≅ target B E n where
  hom := gather B E n
  inv := regroup B E n
  hom_inv_id := gather_regroup B E n
  inv_hom_id := regroup_gather B E n

theorem independentPairingIso_proj (σ : SlotPerm (Fin 3) (Fin (n + 1))) (j : Fin 5) (k : Fin (n + 1)) :
    (pairingSourceReindex B E n σ).hom ≫ (independentPairingIso B E n).hom ≫
      independentPairProjection B E n j k = selectedPair B E n σ j k := by
  change _ ≫ gather B E n ≫ _ = _
  rw [gather_proj, pairingSourceReindex_selectedPair]

/-- The class on the product of independent squares is the product of
the divisor classes pulled back from its individual factors. -/
def independentPairingClass (K : Type*) [Field K] [Algebra ℚ K]
    (D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1) :
    K ⊗[ℚ] (independentPairingProduct B E n).variety.rationalCohomology ((5 * (n + 1)) + 5 * (n + 1)) :=
  divisorCup K (independentPairingProduct B E n).variety (5 * (n + 1)) fun i =>
    let (j, k) := pairingIndices n i
    (evenPullback (independentPairProjection B E n j k) 1).baseChange K
      (((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k))

/-- The crossed pairing class is the actual pullback of the independent
product class under the geometric grouping into squares. -/
theorem pairingClass_pullback_independent (K : Type*) [Field K] [Algebra ℚ K]
    (σ : SlotPerm (Fin 3) (Fin (n + 1)))
    (D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1) :
    ((evenPullback ((pairingSourceReindex B E n σ).hom ≫ (independentPairingIso B E n).hom)
      (5 * (n + 1))).baseChange K) (independentPairingClass B E n K D) = pairingClass K B E n σ D := by
  unfold independentPairingClass pairingClass
  rw [divisorCup_pullback]
  congr 1
  funext i
  rcases pairingIndices n i with ⟨j, k⟩
  simp only
  rw [← LinearMap.comp_apply, ← coefficientEvenPullback_comp, Category.assoc, independentPairingIso_proj]

#print axioms independentPairingIso_proj
#print axioms pairingClass_pullback_independent

end

end Mumford.AllPowersPairings
