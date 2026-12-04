import MumfordUpstream.FiveFactorPairing
import MumfordUpstream.NativeGradedProductKernels

/-! # The middle Künneth component of the independently crossed pairings -/

namespace Mumford.GeometricCorrespondences

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.Betti Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The actual `(n,n)` Künneth component after extending rational coefficients. -/
def middleKunnethImage (X Y : Variety) (n : ℕ) :
    Submodule K (K ⊗[ℚ] (nativeProduct X Y).rationalCohomology (n + n)) :=
  LinearMap.range ((nativeExternalCup X Y n n).baseChange K)

private theorem evenCup_nativeExternal_mem (X Y : Variety) (p q : ℕ)
    (a : X.rationalCohomology p ⊗[ℚ] Y.rationalCohomology p)
    (b : X.rationalCohomology q ⊗[ℚ] Y.rationalCohomology q) :
    evenCup (nativeProduct X Y) p q (nativeExternalCup X Y p p a) (nativeExternalCup X Y q q b) ∈
      LinearMap.range (nativeExternalCup X Y (p + q) (p + q)) := by
  induction a using TensorProduct.inductionOn with
  | add x y hx hy =>
    simpa only [map_add, LinearMap.add_apply] using (LinearMap.range _).add_mem hx hy
  | tmul a b₁ =>
    induction b using TensorProduct.inductionOn with
    | add x y hx hy =>
      simpa only [map_add] using (LinearMap.range _).add_mem hx hy
    | tmul c d =>
      let ac := singularCohomologyCup (TopCat.of X.analyticSpace) p q a c
      let bd := singularCohomologyCup (TopCat.of Y.analyticSpace) p q b₁ d
      refine ⟨(-1 : ℚ) ^ (p * q) • (ac ⊗ₜ[ℚ] bd), ?_⟩
      rw [map_smul]
      have h := cup_external_mul_external (pointsMap (nativeProductFst X Y))
        (pointsMap (nativeProductSnd X Y)) p p q q a b₁ c d
      have hcast {i j : ℕ} (hij : i = j) (v : (nativeProduct X Y).rationalCohomology i) :
          degreeCast (nativeProduct X Y) hij v =
            cohomologyCast (TopCat.toSSet.obj (TopCat.of (nativeProduct X Y).analyticSpace)) (ModuleCat.of ℚ ℚ) hij v := by
        cases hij
        rfl
      simpa only [evenCup, LinearMap.compr₂_apply, hcast] using! h.symm

/-- The cup of two middle Künneth classes again has middle bidegree. -/
theorem coefficientCup_mem_middleKunnethImage (X Y : Variety) (p q : ℕ)
    {a : K ⊗[ℚ] (nativeProduct X Y).rationalCohomology (p + p)}
    {b : K ⊗[ℚ] (nativeProduct X Y).rationalCohomology (q + q)}
    (ha : a ∈ middleKunnethImage K X Y p) (hb : b ∈ middleKunnethImage K X Y q) :
    coefficientCup K (nativeProduct X Y) p q a b ∈ middleKunnethImage K X Y (p + q) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  induction a using TensorProduct.inductionOn with
  | add x y hx hy =>
    simpa only [map_add, LinearMap.add_apply] using (middleKunnethImage K X Y (p + q)).add_mem hx hy
  | tmul a x =>
    induction b using TensorProduct.inductionOn with
    | add u v hu hv =>
      simpa only [map_add] using (middleKunnethImage K X Y (p + q)).add_mem hu hv
    | tmul b y =>
      obtain ⟨z, hz⟩ := evenCup_nativeExternal_mem X Y p q x y
      refine ⟨(a * b) ⊗ₜ[ℚ] z, ?_⟩
      change ((nativeExternalCup X Y (p + q) (p + q)).baseChange K) ((a * b) ⊗ₜ[ℚ] z) =
        coefficientCup K (nativeProduct X Y) p q
          (((nativeExternalCup X Y p p).baseChange K) (a ⊗ₜ[ℚ] x))
          (((nativeExternalCup X Y q q).baseChange K) (b ⊗ₜ[ℚ] y))
      simp only [LinearMap.baseChange_tmul, coefficientCup_tmul, hz]

/-- An ordered product of mixed degree-two classes lies in the middle
Künneth component of the actual product. -/
theorem divisorCup_mem_middleKunnethImage (X Y : Variety) (n : ℕ)
    (a : Fin n → K ⊗[ℚ] (nativeProduct X Y).rationalCohomology 2)
    (ha : ∀ j, a j ∈ middleKunnethImage K X Y 1) :
    divisorCup K (nativeProduct X Y) n a ∈ middleKunnethImage K X Y n := by
  induction n with
  | zero =>
    let u (V : Variety) := Cycles.Functoriality.UnitCap.cohomologyUnit V
    refine ⟨(1 : K) ⊗ₜ[ℚ] (u X ⊗ₜ[ℚ] u Y), ?_⟩
    rw [LinearMap.baseChange_tmul]
    change (1 : K) ⊗ₜ[ℚ] singularCohomologyCup (TopCat.of (nativeProduct X Y).analyticSpace) 0 0
        (pullback (nativeProductFst X Y) 0 (u X)) (pullback (nativeProductSnd X Y) 0 (u Y)) =
      (1 : K) ⊗ₜ[ℚ] u (nativeProduct X Y)
    have hf : pullback (nativeProductFst X Y) 0 (u X) = u (nativeProduct X Y) := pullback_cupUnit _
    have hg : pullback (nativeProductSnd X Y) 0 (u Y) = u (nativeProduct X Y) := pullback_cupUnit _
    rw [hf, hg]
    exact congrArg (fun z => (1 : K) ⊗ₜ[ℚ] z)
      (cohomologyCup_cupUnit (TopCat.toSSet.obj (TopCat.of (nativeProduct X Y).analyticSpace)) (u (nativeProduct X Y)))
  | succ n ih =>
    exact coefficientCup_mem_middleKunnethImage K X Y n 1 (ih _ fun j => ha j.castSucc) (ha (Fin.last n))

end

end Mumford.GeometricCorrespondences

namespace Mumford.AllPowersPairings

open CategoryTheory CartesianMonoidalCategory OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.SlotInvariants
open Mumford.PairingCycleConstruction Mumford.PairingEndomorphismTwists
open Mumford.Betti
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The two actual factor pullbacks, before taking the exterior cup. -/
def selectedPairTensorPullback (B E : AbelianVariety) (n : ℕ)
    (σ : SlotPerm (Fin 3) (Fin (n + 1))) (j : Fin 5) (k : Fin (n + 1)) :
    ScalarH1Pair (K := K) (auxiliaryFactor B E j) →ₗ[K] ScalarH1Pair (K := K) (halfProduct B E n) :=
  let f (i : Fin (n + 1)) :=
    factorProjection n (fun _ => auxiliaryProduct B E) i ≫ factorProjection 4 (auxiliaryFactor B E) j
  (TensorProduct.map (pullback (f k) 1) (pullback (f (secondIndex σ j k)) 1)).baseChange K

/-- Exterior cup commutes with the specified pair of projections and the
actual independent matching on the two half products. -/
theorem selectedPair_pullback_tensor (B E : AbelianVariety) (n : ℕ)
    (σ : SlotPerm (Fin 3) (Fin (n + 1))) (j : Fin 5) (k : Fin (n + 1))
    (z : ScalarH1Pair (K := K) (auxiliaryFactor B E j)) :
    ((nativeExternalCup (halfProduct B E n).variety (halfProduct B E n).variety 1 1).baseChange K)
      (selectedPairTensorPullback K B E n σ j k z) =
    ((evenPullback (selectedPair B E n σ j k) 1).baseChange K)
      ((mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K z) := by
  let X := (halfProduct B E n).variety
  let A := auxiliaryFactor B E j
  let f : X.toOver ⟶ A.toOver :=
    factorProjection n (fun _ => auxiliaryProduct B E) k ≫ factorProjection 4 (auxiliaryFactor B E) j
  let g : X.toOver ⟶ A.toOver :=
    factorProjection n (fun _ => auxiliaryProduct B E) (secondIndex σ j k) ≫
      factorProjection 4 (auxiliaryFactor B E) j
  let L := TensorProduct.map (pullback f 1) (pullback g 1)
  have h₁ : selectedPair B E n σ j k ≫ nativeProductFst A.variety A.variety = nativeProductFst X X ≫ f := by
    exact CartesianMonoidalCategory.lift_fst _ _
  have h₂ : selectedPair B E n σ j k ≫ nativeProductSnd A.variety A.variety = nativeProductSnd X X ≫ g := by
    exact CartesianMonoidalCategory.lift_snd _ _
  have h : (nativeExternalCup X X 1 1).comp L =
      (evenPullback (selectedPair B E n σ j k) 1).comp (mixedExternal A A) := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      change nativeExternalCup X X 1 1 (TensorProduct.map (pullback f 1) (pullback g 1) (a ⊗ₜ[ℚ] b)) = _
      rw [TensorProduct.map_tmul]
      exact (pullback_externalCup_distributes (nativeProductFst X X) (nativeProductSnd X X)
        (nativeProductFst A.variety A.variety) (nativeProductSnd A.variety A.variety) f g
        (selectedPair B E n σ j k) h₁ h₂ 1 1 a b).symm
  have hK := congrArg (LinearMap.baseChange K) h
  simp only [LinearMap.baseChange_comp] at hK
  exact DFunLike.congr_fun hK z

private theorem selectedPair_pullback_mixed (B E : AbelianVariety) (n : ℕ)
    (σ : SlotPerm (Fin 3) (Fin (n + 1))) (j : Fin 5) (k : Fin (n + 1))
    (z : ScalarH1Pair (K := K) (auxiliaryFactor B E j)) :
    ((evenPullback (selectedPair B E n σ j k) 1).baseChange K)
      ((mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K z) ∈
      middleKunnethImage K (halfProduct B E n).variety (halfProduct B E n).variety 1 :=
  ⟨selectedPairTensorPullback K B E n σ j k z, selectedPair_pullback_tensor K B E n σ j k z⟩

/-- Whenever the chosen divisors have the individual mixed polarization
classes from the sixfold and elliptic factors, their crossed class belongs
to the `(5q,5q)` component of the two actual half products. -/
theorem pairingClass_mem_middleKunnethImage (B E : AbelianVariety) (n : ℕ)
    (σ : SlotPerm (Fin 3) (Fin (n + 1)))
    (D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (hD : ∀ j k, ∃ z : ScalarH1Pair (K := K) (auxiliaryFactor B E j),
      ((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k) =
        (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K z) :
    pairingClass K B E n σ D ∈ middleKunnethImage K (halfProduct B E n).variety (halfProduct B E n).variety
      (5 * (n + 1)) := by
  unfold pairingClass
  apply divisorCup_mem_middleKunnethImage
  intro i
  rcases pairingIndices n i with ⟨j, k⟩
  obtain ⟨z, hz⟩ := hD j k
  dsimp only
  rw [hz]
  exact selectedPair_pullback_mixed K B E n σ j k z

/-- The explicit product of the five inverse-polarization tensors has
middle Künneth degree after any of the actual independent reindexings. -/
theorem independentMixedPairingClass_pullback_mem_middle (B E : AbelianVariety) (n : ℕ)
    (u : Fin 3 → ScalarH1Pair (K := K) B) (v : ScalarH1Pair (K := K) E)
    (σ : SlotPerm (Fin 3) (Fin (n + 1))) :
    ((evenPullback ((pairingSourceReindex B E n σ).hom ≫ (independentPairingIso B E n).hom)
      (5 * (n + 1))).baseChange K) (independentMixedPairingClass B E n u v) ∈
      middleKunnethImage K (halfProduct B E n).variety (halfProduct B E n).variety (5 * (n + 1)) := by
  unfold independentMixedPairingClass
  rw [divisorCup_pullback]
  apply divisorCup_mem_middleKunnethImage
  intro i
  rcases pairingIndices n i with ⟨j, k⟩
  simp only
  rw [← LinearMap.comp_apply, ← coefficientEvenPullback_comp, Category.assoc, independentPairingIso_proj]
  exact selectedPair_pullback_mixed K B E n σ j k (fiveInversePolarizations B E u v j)

#print axioms pairingClass_mem_middleKunnethImage
#print axioms independentMixedPairingClass_pullback_mem_middle

end

end Mumford.AllPowersPairings
