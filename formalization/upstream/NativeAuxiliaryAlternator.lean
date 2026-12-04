import MumfordUpstream.NativeExteriorCorrespondence
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs

/-! # The exterior-cube correspondence on the auxiliary abelian product -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.ExteriorSquare (geometricCupComparison)
open Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Permute the three sixfold factors and fix the two elliptic factors. -/
def auxiliaryCubePermutation (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  (finSumFinEquiv (m := 3) (n := 2)).permCongr (Equiv.sumCongr π (Equiv.refl (Fin 2)))

@[simp] theorem auxiliaryCubePermutation_castAdd (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    auxiliaryCubePermutation π (i.castAdd 2) = (π i).castAdd 2 := by
  change (finSumFinEquiv (m := 3) (n := 2))
    ((Equiv.sumCongr π (Equiv.refl (Fin 2)))
      ((finSumFinEquiv (m := 3) (n := 2)).symm
        ((finSumFinEquiv (m := 3) (n := 2)) (Sum.inl i)))) = _
  rw [Equiv.symm_apply_apply] <;> rfl

@[simp] theorem auxiliaryCubePermutation_natAdd (π : Equiv.Perm (Fin 3)) (i : Fin 2) :
    auxiliaryCubePermutation π (Fin.natAdd 3 i) = Fin.natAdd 3 i := by
  change (finSumFinEquiv (m := 3) (n := 2))
    ((Equiv.sumCongr π (Equiv.refl (Fin 2)))
      ((finSumFinEquiv (m := 3) (n := 2)).symm
        ((finSumFinEquiv (m := 3) (n := 2)) (Sum.inr i)))) = _
  rw [Equiv.symm_apply_apply] <;> rfl

@[simp] theorem auxiliaryCubePermutation_sign (π : Equiv.Perm (Fin 3)) :
    (auxiliaryCubePermutation π).sign = π.sign := by
  simp [auxiliaryCubePermutation, Equiv.Perm.sign_sumCongr]

theorem auxiliaryCubePermutation_preserves_factor (B E : AbelianVariety)
    (π : Equiv.Perm (Fin 3)) (i : Fin 5) :
    auxiliaryFactor B E (auxiliaryCubePermutation π i) = auxiliaryFactor B E i := by
  refine Fin.addCases (m := 3) (n := 2) ?_ ?_ i
  · intro j
    rw [auxiliaryCubePermutation_castAdd]
    simp [auxiliaryFactor, (π j).isLt, j.isLt]
  · intro j
    rw [auxiliaryCubePermutation_natAdd]

/-- The average over the six geometric factor permutations realizes
the exterior cube of the three degree-one sixfold factors inside the
actual fifth Betti group, with both elliptic factors fixed. -/
theorem exists_auxiliary_exterior_cube_cycle (B E : AbelianVariety)
    (n : ℕ) (hn : 5 + n = 2 * (auxiliaryProduct B E).variety.complexDimension) :
    let A := auxiliaryFactor B E
    let X := (auxiliaryProduct B E).variety
    ∃ z : RationalDimensionCycle (nativeProduct X X) X.complexDimension,
      ∀ (K : Type*) [Field K] [Algebra ℚ K] (v : ∀ i, K ⊗[ℚ] (A i).variety.rationalCohomology 1),
        (endocycleActionLinear X 5 n hn z).baseChange K (nativeH1ProductClass K 4 A v) =
          ∑ π : Equiv.Perm (Fin 3), (1 / 6 : ℚ) • π.sign •
            nativeH1ProductClass K 4 A
              (permutedNativeSlots K 4 A (auxiliaryCubePermutation π)
                (auxiliaryCubePermutation_preserves_factor B E π) v) := by
  let X := (finiteProduct 4 (auxiliaryFactor B E))
  let J := Albanese.HodgeComparisonIs.CM.Construction.canonicalH1 X.variety
  let C := geometricCupComparison X J rfl rfl
  have hn' : 5 + n = 2 * X.variety.complexDimension := hn
  obtain ⟨z, hz⟩ := exists_exterior_permutation_cycle 4 (auxiliaryFactor B E) auxiliaryCubePermutation
    (fun _ => 1 / 6) (auxiliaryCubePermutation_preserves_factor B E) C n hn'
  refine ⟨z, ?_⟩
  intro K _ _ v
  change (endocycleActionLinear X.variety 5 n hn' z).baseChange K _ = _
  exact (hz K v).trans (Finset.sum_congr rfl fun π _ => by rw [auxiliaryCubePermutation_sign])

#print axioms exists_auxiliary_exterior_cube_cycle

end

end Mumford.AbelianProducts
