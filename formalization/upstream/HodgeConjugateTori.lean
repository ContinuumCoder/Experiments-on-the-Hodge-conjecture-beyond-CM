import MumfordUpstream.HodgeStabilizer
import Mumford.ComplexLinearDescent

/-! # The coefficient conjugates of the Hodge torus detect noncommutativity -/

namespace Mumford.HodgeCircle

open Matrix Module Mumford.ComplexLinearDescent
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM

noncomputable section

variable {ι U : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup U] [Module ℚ U]

private abbrev Mat := Matrix ι ι ℂ

/-- Matrices of the complexified circle and all its coefficient-Galois conjugates
in the chosen rational basis. The automorphisms need not be continuous. -/
def conjugatesOfCircle (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U) : Set (Mat (ι := ι)) :=
  Set.range fun p : (ℂ ≃ₐ[ℚ] ℂ) × ℂˣ =>
    p.1.toRingHom.mapMatrix (endomorphismMatrix (b.baseChange ℂ) (weightOneAction H p.2))

private theorem conjugatesOfCircle_stable (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {X : Mat (ι := ι)} (hX : X ∈ conjugatesOfCircle H b) :
    σ.toRingHom.mapMatrix X ∈ conjugatesOfCircle H b := by
  obtain ⟨⟨τ, z⟩, rfl⟩ := hX
  exact ⟨⟨τ.trans σ, z⟩, rfl⟩

private theorem matrixCentralizer_stable {S : Set (Mat (ι := ι))}
    (hS : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) {X}, X ∈ S → σ.toRingHom.mapMatrix X ∈ S)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {X : Mat (ι := ι)} (hX : X ∈ Subalgebra.centralizer ℂ S) :
    σ.toRingHom.mapMatrix X ∈ Subalgebra.centralizer ℂ S := by
  apply (Subalgebra.mem_centralizer_iff ℂ).mpr
  intro Y hY
  have h := (Subalgebra.mem_centralizer_iff ℂ).mp hX _ (hS σ.symm hY)
  have hY' : σ.toRingHom.mapMatrix (σ.symm.toRingHom.mapMatrix Y) = Y := by
    ext i j
    exact σ.apply_symm_apply (Y i j)
  have hm := congrArg σ.toRingHom.mapMatrix h
  simpa only [map_mul, hY'] using hm

private def uncurryMatrix : (ι × ι → ℂ) ≃ₗ[ℂ] Mat (ι := ι) where
  toFun x := fun i j => x (i,j)
  invFun M := fun ij => M ij.1 ij.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def matrixOfEquiv (b : Basis ι ℚ U) :
    (Complexification U ≃ₗ[ℂ] Complexification U) →* Mat (ι := ι) where
  toFun g := LinearMap.toMatrixAlgEquiv (b.baseChange ℂ) g.toLinearMap
  map_one' := (LinearMap.toMatrixAlgEquiv (b.baseChange ℂ)).map_one
  map_mul' f g := (LinearMap.toMatrixAlgEquiv (b.baseChange ℂ)).map_mul f.toLinearMap g.toLinearMap

private theorem matrixOfEquiv_eq (b : Basis ι ℚ U) (g : Complexification U ≃ₗ[ℂ] Complexification U) :
    matrixOfEquiv b g = endomorphismMatrix (b.baseChange ℂ) g.toLinearMap := by
  ext i j
  exact LinearMap.toMatrixAlgEquiv_apply _ _ _ _

private theorem matrixOfEquiv_injective (b : Basis ι ℚ U) : Function.Injective (matrixOfEquiv b) := by
  intro f g h
  exact LinearEquiv.toLinearMap_injective ((LinearMap.toMatrixAlgEquiv (b.baseChange ℂ)).injective h)

private theorem commute_map_inv {G M : Type*} [Group G] [Monoid M] (m : G →* M)
    (g : G) {z : M} (h : Commute z (m g)) : Commute z (m g⁻¹) := by
  let u : Mˣ := ⟨m g, m g⁻¹,
    (m.map_mul g g⁻¹).symm.trans ((congrArg m (mul_inv_cancel g)).trans m.map_one),
    (m.map_mul g⁻¹ g).symm.trans ((congrArg m (inv_mul_cancel g)).trans m.map_one)⟩
  exact Commute.units_inv_right (show Commute z (↑u : M) from h)

private def matrixCentralizerGroup (b : Basis ι ℚ U) (S : Set (Mat (ι := ι))) :
    Subgroup (Complexification U ≃ₗ[ℂ] Complexification U) where
  carrier := {g | matrixOfEquiv b g ∈ Subalgebra.centralizer ℂ S}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg
    change matrixOfEquiv b (f * g) ∈ Subalgebra.centralizer ℂ S
    rw [map_mul]
    exact (Subalgebra.centralizer ℂ S).mul_mem hf hg
  inv_mem' := by
    intro f hf
    show matrixOfEquiv b f⁻¹ ∈ Subalgebra.centralizer ℂ S
    refine (Subalgebra.mem_centralizer_iff ℂ).mpr ?_
    intro Z hZ
    exact commute_map_inv (matrixOfEquiv b) f ((Subalgebra.mem_centralizer_iff ℂ).mp hf Z hZ)

private theorem matrixCentralizerGroup_isRationalAlgebraic (b : Basis ι ℚ U) (S : Set (Mat (ι := ι)))
    (hS : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) {X}, X ∈ S → σ.toRingHom.mapMatrix X ∈ S) :
    IsRationalAlgebraic b (matrixCentralizerGroup b S) := by
  let D := Subalgebra.centralizer ℂ S
  let V := D.toSubmodule.comap (uncurryMatrix (ι := ι)).toLinearMap
  have hV (σ : ℂ ≃ₐ[ℚ] ℂ) (x : ι × ι → ℂ) (hx : x ∈ V) : (fun k => σ (x k)) ∈ V :=
    matrixCentralizer_stable hS σ hx
  obtain ⟨n, p, c, hc⟩ := exists_rational_coordinate_equations V hV
  let P (k : ι × ι) : MvPolynomial (ι × ι) ℚ :=
    MvPolynomial.X k - ∑ j, MvPolynomial.C (c j k) * MvPolynomial.X (p j)
  refine ⟨Set.range P, fun g => ?_⟩
  let M := endomorphismMatrix (b.baseChange ℂ) g.toLinearMap
  have h : g ∈ matrixCentralizerGroup b S ↔ (fun ij : ι × ι => M ij.1 ij.2) ∈ V := by
    change matrixOfEquiv b g ∈ D ↔ M ∈ D
    rw [matrixOfEquiv_eq]
  rw [h, hc]
  constructor
  · rintro h _ ⟨k, rfl⟩
    change MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : ι × ι => M ij.1 ij.2) (P k) = 0
    simpa [P, sub_eq_zero] using h k
  · intro h k
    have hP := h (P k) (Set.mem_range_self k)
    change MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : ι × ι => M ij.1 ij.2) (P k) = 0 at hP
    simpa [P, sub_eq_zero] using hP

/-- If every pair of coefficient-Galois conjugate Hodge-circle matrices
commutes, the actual rational algebraic Hodge group is commutative.
This follows from rational equations for the double centralizer. -/
theorem rationalHodgeGroup_commute_of_conjugateTori (H : WeightOneHodgeStructure U)
    (b : Basis ι ℚ U) (hComm : ∀ X ∈ conjugatesOfCircle H b, ∀ Y ∈ conjugatesOfCircle H b, Commute X Y) :
    ∀ f ∈ rationalAlgebraicHodgeGroup H b,
      ∀ g ∈ rationalAlgebraicHodgeGroup H b, Commute f g := by
  let := H.finiteDimensional
  let C := conjugatesOfCircle H b
  let Z := Subalgebra.centralizer ℂ C
  let D := Subalgebra.centralizer ℂ (Z : Set (Mat (ι := ι)))
  have hCZ : C ⊆ (Z : Set (Mat (ι := ι))) := by
    intro X hX
    exact (Subalgebra.mem_centralizer_iff ℂ).mpr fun Y hY => hComm Y hY X hX
  have hDZ : (D : Set (Mat (ι := ι))) ⊆ (Z : Set (Mat (ι := ι))) := by
    intro X hX
    exact (Subalgebra.mem_centralizer_iff ℂ).mpr fun Y hY => (Subalgebra.mem_centralizer_iff ℂ).mp hX Y (hCZ hY)
  have hCD : C ⊆ (D : Set (Mat (ι := ι))) := by
    intro X hX
    exact (Subalgebra.mem_centralizer_iff ℂ).mpr fun Y hY => ((Subalgebra.mem_centralizer_iff ℂ).mp hY X hX).symm
  let G := matrixCentralizerGroup b (Z : Set (Mat (ι := ι)))
  have hG : IsRationalAlgebraic b G := matrixCentralizerGroup_isRationalAlgebraic b _
    (matrixCentralizer_stable (conjugatesOfCircle_stable H b))
  have hg : rationalAlgebraicHodgeGroup H b ≤ G := by
    apply rationalAlgebraicHodgeGroup_le H b hG
    intro z
    change matrixOfEquiv b (weightOneEquiv H z) ∈ D
    apply hCD
    refine ⟨⟨AlgEquiv.refl, z⟩, ?_⟩
    rw [matrixOfEquiv_eq]
    rfl
  intro f hf g hgg
  have hff : matrixOfEquiv b f ∈ D := hg hf
  have hgg' : matrixOfEquiv b g ∈ D := hg hgg
  apply matrixOfEquiv_injective b
  rw [map_mul, map_mul]
  exact (Subalgebra.mem_centralizer_iff ℂ).mp hgg' _ (hDZ hff)

#print axioms rationalHodgeGroup_commute_of_conjugateTori

/-- Noncommutativity of the rational Hodge group is witnessed by the
original circle and one coefficient conjugate of the circle. -/
theorem exists_noncommuting_conjugate_circle (H : WeightOneHodgeStructure U)
    (b : Basis ι ℚ U)
    (hNoncomm : ¬ ∀ f ∈ rationalAlgebraicHodgeGroup H b,
      ∀ g ∈ rationalAlgebraicHodgeGroup H b, Commute f g) :
    ∃ (σ : ℂ ≃ₐ[ℚ] ℂ) (z w : ℂˣ),
      ¬ Commute (endomorphismMatrix (b.baseChange ℂ) (weightOneAction H z))
        (σ.toRingHom.mapMatrix (endomorphismMatrix (b.baseChange ℂ) (weightOneAction H w))) := by
  by_contra! h
  apply hNoncomm
  apply rationalHodgeGroup_commute_of_conjugateTori H b
  rintro X ⟨⟨τ, z⟩, rfl⟩ Y ⟨⟨σ, w⟩, rfl⟩
  let C (u : ℂˣ) := endomorphismMatrix (b.baseChange ℂ) (weightOneAction H u)
  have hc := (h (σ.trans τ.symm) z w).map τ.toRingHom.mapMatrix
  have hEq : τ.toRingHom.mapMatrix ((σ.trans τ.symm).toRingHom.mapMatrix (C w)) =
     σ.toRingHom.mapMatrix (C w) := by
    ext i j
    exact τ.apply_symm_apply (σ (C w i j))
  rw [hEq] at hc
  exact hc

#print axioms exists_noncommuting_conjugate_circle

end

end Mumford.HodgeCircle
