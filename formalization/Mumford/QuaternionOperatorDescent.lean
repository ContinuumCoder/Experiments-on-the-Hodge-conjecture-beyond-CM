import Mumford.QuadraticEndomorphismDescent
import Mumford.QuaternionMatrixDescent
import Mumford.QuaternionSectorGalois

/-! # Restriction and extension of the descended tensor operators -/

namespace Mumford.QuaternionMatrixDescent

open Module Mumford.QuaternionTriple Mumford.QuaternionSector Mumford.QuaternionTensor
open Mumford.QuadraticSemilinearDescent
open scoped TensorProduct

noncomputable section

variable {k K E L : Type*} [Field k] [CharZero k] [Field K] [Field E] [Field L]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [Algebra K L]
  [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L]

private theorem quadraticOperator_smul (t : L ≃+* L) (B : Fin 3 → L) (a : L) (v : SplitModule L) :
    quadraticOperator t B (a • v) = t a • quadraticOperator t B v := by
  funext i
  simp [quadraticOperator, tensorSecondGenerator_mulVec, mul_left_comm]

variable (τ : Fin 3 ≃ (E →ₐ[K] L)) (hE : finrank K E = 3)

private def extendSectorEnd (f : End K (TensorModule K E)) : End L (SplitModule L) :=
  let e := sectorCoordinateEquiv τ hE
  e.toLinearMap.comp ((f.baseChange L).comp e.symm.toLinearMap)

private theorem extendSectorEnd_tmul (f : End K (TensorModule K E)) (a : L) (v : TensorModule K E) :
    extendSectorEnd τ hE f (a • sectorCoordinates τ v) = a • sectorCoordinates τ (f v) := by
  let e := sectorCoordinateEquiv τ hE
  rw [← sectorCoordinateEquiv_tmul τ hE a v, ← sectorCoordinateEquiv_tmul τ hE a (f v)]
  change e (f.baseChange L (e.symm (e _))) = e _
  rw [e.symm_apply_apply, LinearMap.baseChange_tmul]

variable (g : K ≃ₐ[k] K) (J : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
  (t : L ≃+* L) (B : Fin 3 → L)
  (hJ : ∀ v, sectorCoordinates τ (J v) = quadraticOperator t B (sectorCoordinates τ v))

include hJ in
private theorem restrictOperators_commute (f : operators τ t B) :
    restrictOperators τ t B f ∈ commutingEnd g J := by
  intro v
  apply sectorCoordinates_injective τ
  rw [hJ, restrictOperators_coordinates, restrictOperators_coordinates, hJ]
  exact f.property.2 _

include hJ in
private theorem extendSectorEnd_mem (f : commutingEnd g J) : extendSectorEnd τ hE f.val ∈ operators τ t B := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨v, rfl⟩
    refine ⟨f.val v, ?_⟩
    change sectorCoordinates τ (f.val v) = extendSectorEnd τ hE f.val (sectorCoordinates τ v)
    simpa using (extendSectorEnd_tmul τ hE f.val 1 v).symm
  · intro x
    let e := sectorCoordinateEquiv τ hE
    obtain ⟨z, rfl⟩ := e.surjective x
    induction z using TensorProduct.induction_on with
    | zero => simp [quadraticOperator_zero]
    | tmul a v =>
      change quadraticOperator t B (extendSectorEnd τ hE f.val (e (a ⊗ₜ[K] v))) =
        extendSectorEnd τ hE f.val (quadraticOperator t B (e (a ⊗ₜ[K] v)))
      rw [show e (a ⊗ₜ[K] v) = a • sectorCoordinates τ v from sectorCoordinateEquiv_tmul τ hE a v,
        extendSectorEnd_tmul, quadraticOperator_smul, quadraticOperator_smul, ← hJ, ← hJ,
        extendSectorEnd_tmul, f.property v]
    | add z w hz hw => simp [map_add, quadraticOperator_add, hz, hw]

/-- Restricting a split operator to the integral sectors gives exactly the
endomorphisms over the quadratic field that commute with its conjugation. -/
def operatorsEquivCommutingEnd : operators τ t B ≃+* commutingEnd g J := by
  let r : operators τ t B →+* commutingEnd g J :=
    (restrictOperators τ t B).codRestrict (commutingEnd g J) (restrictOperators_commute τ g J t B hJ)
  refine RingEquiv.ofBijective r ⟨?_, ?_⟩
  · intro f₁ f₂ he
    have hh : restrictOperators τ t B f₁ = restrictOperators τ t B f₂ := congrArg Subtype.val he
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    let e := sectorCoordinateEquiv τ hE
    obtain ⟨z, rfl⟩ := e.surjective x
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [show e (a ⊗ₜ[K] v) = a • sectorCoordinates τ v from sectorCoordinateEquiv_tmul τ hE a v,
        map_smul, map_smul, ← restrictOperators_coordinates, ← restrictOperators_coordinates, hh]
    | add z w hz hw => simp [map_add, hz, hw]
  · intro f
    let a : operators τ t B := ⟨extendSectorEnd τ hE f.val, extendSectorEnd_mem τ hE g J t B hJ f⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply sectorCoordinates_injective τ
    change sectorCoordinates τ (restrictOperators τ t B a v) = sectorCoordinates τ (f.val v)
    rw [restrictOperators_coordinates]
    simpa only [a, one_smul] using extendSectorEnd_tmul τ hE f.val 1 v

/-- Over a Galois splitting field, preserving the four ground-field sectors
is equivalent to commuting with the actual coefficient and label action. -/
theorem preservesSectors_iff_commute [IsGalois K L] (hdegree : finrank K E = 3) (f : End L (SplitModule L)) :
    (∀ v ∈ LinearMap.range (sectorCoordinateMap τ), f v ∈ LinearMap.range (sectorCoordinateMap τ)) ↔
      ∀ σ : L ≃ₐ[K] L, ∀ v, sectorGaloisAction τ σ (f v) = f (sectorGaloisAction τ σ v) := by
  constructor
  · intro hf σ v
    let e := sectorCoordinateEquiv τ hdegree
    obtain ⟨w, rfl⟩ := e.surjective v
    induction w using TensorProduct.induction_on with
    | zero => rw [e.map_zero, f.map_zero, (sectorGaloisAction τ σ).map_zero, f.map_zero]
    | add w z hw hz =>
      rw [e.map_add, f.map_add, (sectorGaloisAction τ σ).map_add, (sectorGaloisAction τ σ).map_add,
        f.map_add, hw, hz]
    | tmul a v =>
      have h₀ := sectorGaloisAction_coordinates τ σ v
      have hv : sectorCoordinates τ v ∈ LinearMap.range (sectorCoordinateMap τ) := ⟨v, rfl⟩
      have h₁ := (mem_sectorCoordinates_range_iff_fixed τ hdegree _).mp (hf _ hv) σ
      change sectorGaloisAction τ σ (f (e (a ⊗ₜ[K] v))) = f (sectorGaloisAction τ σ (e (a ⊗ₜ[K] v)))
      rw [show e (a ⊗ₜ[K] v) = a • sectorCoordinates τ v from sectorCoordinateEquiv_tmul τ hdegree a v,
        map_smul, map_smulₛₗ, map_smulₛₗ, h₀, h₁, map_smul]
  · intro hf v hv
    apply (mem_sectorCoordinates_range_iff_fixed τ hdegree _).mpr
    intro σ
    rw [hf, (mem_sectorCoordinates_range_iff_fixed τ hdegree _).mp hv]

theorem mem_operators_iff_galois [IsGalois K L] (hdegree : finrank K E = 3) (f : End L (SplitModule L)) :
    f ∈ operators τ t B ↔
      (∀ σ : L ≃ₐ[K] L, ∀ v, sectorGaloisAction τ σ (f v) = f (sectorGaloisAction τ σ v)) ∧
      (∀ v, quadraticOperator t B (f v) = f (quadraticOperator t B v)) := by
  exact and_congr_left' (preservesSectors_iff_commute τ hdegree f)

#print axioms operatorsEquivCommutingEnd
#print axioms mem_operators_iff_galois

end

end Mumford.QuaternionMatrixDescent
