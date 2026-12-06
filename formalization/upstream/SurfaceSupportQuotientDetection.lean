import MumfordUpstream.BettiProjectionFormula
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe
import OAI.AlgebraicGeometry.CycleClass.Geometric.Span
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Algebraic Poincaré-dual classes give finitely many actual irreducible
surface supports detecting a quotient of middle cohomology. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem middlePairing_surjective (W : Variety) (hW : W.complexDimension = 4) :
    Function.Surjective (pairingLinear W 4 4 (by omega)) := by
  let _ : FiniteDimensional ℚ (W.rationalCohomology 4) := integralProjective_cohomology_finite W 4
  let P := pairingLinear W 4 4 (by omega)
  have hr : Module.finrank ℚ (W.rationalCohomology 4) =
      Module.finrank ℚ (Module.Dual ℚ (W.rationalCohomology 4)) :=
    (Subspace.dual_finrank_eq).symm
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp
  intro a b h
  apply eq_of_pairing_eq W 4 4 (by omega)
  exact fun c => DFunLike.congr_fun h c

/-- If classes in the Poincaré annihilator of a quotient kernel are
algebraic, a finite family of their irreducible supports detects the
original quotient. The individual support classes may have larger span. -/
theorem exists_surfaceSupports_detecting_middleQuotient
    (W : Variety) (hW : W.complexDimension = 4) {L : Type} [AddCommGroup L] [Module ℚ L]
    [FiniteDimensional ℚ L] (q : W.rationalCohomology 4 →ₗ[ℚ] L)
    (hAlg : ∀ a : W.rationalCohomology 4,
      (∀ x, q x = 0 → pairing W 4 4 (by omega) a x = 0) → a ∈ W.rationalAlgebraicClasses 2) :
    ∃ (n : ℕ) (T : Fin n → DimensionCycleSupport W 2),
      ∀ x : W.rationalCohomology 4,
        (∀ i, pairing W 4 4 (by omega) (T i).rationalCycleClass x = 0) → q x = 0 := by
  classical
  let B := Module.finBasis ℚ L
  let J := Fin (Module.finrank ℚ L)
  have hTest (j : J) : ∃ a : W.rationalCohomology 4,
      pairingLinear W 4 4 (by omega) a = (B.coord j).comp q :=
    middlePairing_surjective W hW ((B.coord j).comp q)
  choose a ha using hTest
  have hAlg' (j : J) : a j ∈ W.rationalAlgebraicClasses 2 := by
    apply hAlg
    intro x hx
    have h := DFunLike.congr_fun (ha j) x
    change pairing W 4 4 (by omega) (a j) x = B.coord j (q x) at h
    rw [hx,map_zero] at h
    exact h
  choose Z hZ using fun j : J => (W.mem_rationalAlgebraicClasses_iff 2 (a j)).mp (hAlg' j)
  let I := Σ j : J, (Z j).support
  let E : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let T := fun i : Fin (Fintype.card I) => (E i).2.val
  refine ⟨Fintype.card I,T,?_⟩
  intro x hx
  apply B.repr.injective
  ext j
  change B.coord j (q x) = B.coord j 0
  rw [map_zero]
  have h := DFunLike.congr_fun (ha j) x
  change pairing W 4 4 (by omega) (a j) x = B.coord j (q x) at h
  rw [← h]
  let P := (pairingLinear W 4 4 (by omega)).flip x
  change P (a j) = 0
  rw [← hZ j,W.rationalCycleClass_apply,Finsupp.sum]
  simp only [map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro d hd
  have ht := hx (E.symm ⟨j,⟨d,hd⟩⟩)
  change P ((E (E.symm ⟨j,⟨d,hd⟩⟩)).2.val.rationalCycleClass) = 0 at ht
  rw [E.apply_symm_apply] at ht
  rw [ht,smul_zero]

#print axioms exists_surfaceSupports_detecting_middleQuotient

end

end Mumford.Betti

