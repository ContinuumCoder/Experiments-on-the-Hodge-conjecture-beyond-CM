import MumfordUpstream.MumfordCommutingTori
import MumfordUpstream.HodgeOrbitPolarization
import MumfordUpstream.PolarizedDiagonalAlgebra
import MumfordUpstream.CMHodgeProduct
import Mumford.CMEtaleModel

/-! # CM data from the commutative branch of the cubic Hodge group -/

namespace Mumford.HodgeCircle

open Matrix Module Mumford.PowerTensorCoordinates Mumford.RankOneTorusContraction
open Mumford.AbelianPowerHodge (singleWordBasis singleWordBasis_apply)
open Mumford.ComplexMatrixRationalForm Mumford.CMEtaleModel Mumford.SplitComplexCharacters
open Mumford.CMHodgeProduct
open Mumford.Contractions (embeddingPermutation)
open Mumford.ComplexEmbeddingTransitivity
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private abbrev SL₂ := SL(2, ℂ)
private abbrev GaloisCoeff := ℂ ≃ₐ[ℚ] ℂ
private abbrev Word := FactorWord

variable {U : Type*} [AddCommGroup U] [Module ℚ U] {ι : Type} [Fintype ι] [LinearOrder ι]

private theorem orbitCentralizer_is_stable (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (σ : GaloisCoeff) (X : Matrix ι ι ℂ) (hX : X ∈ Subalgebra.centralizer ℂ (conjugatesOfCircle H b₀)) :
    σ.toRingHom.mapMatrix X ∈ Subalgebra.centralizer ℂ (conjugatesOfCircle H b₀) := by
  apply (Subalgebra.mem_centralizer_iff ℂ).mpr
  rintro Y ⟨⟨τ,z⟩, rfl⟩
  let S := endomorphismMatrix (b₀.baseChange ℂ) (weightOneAction H z)
  have hY : (τ.trans σ.symm).toRingHom.mapMatrix S ∈ conjugatesOfCircle H b₀ :=
    ⟨⟨τ.trans σ.symm,z⟩, rfl⟩
  have hc := (Subalgebra.mem_centralizer_iff ℂ).mp hX _ hY
  have he : σ.toRingHom.mapMatrix ((τ.trans σ.symm).toRingHom.mapMatrix S) = τ.toRingHom.mapMatrix S := by
    ext i j
    exact σ.apply_symm_apply (τ (S i j))
  have h := congrArg σ.toRingHom.mapMatrix hc
  simpa only [map_mul, he] using h

private theorem toMatrix_rationalAction (b₀ : Basis ι ℚ U) (D : Subalgebra ℂ (Matrix ι ι ℂ))
    (a : rationalMatrixAlgebra D) :
    (LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)) ((rationalMatrixAction b₀ D a).baseChange ℂ) =
      (rationalMatrixInclusion D a).val := by
  rw [matrix_baseChange]
  change (algebraMap ℚ ℂ).mapMatrix ((LinearMap.toMatrixAlgEquiv b₀)
    ((LinearMap.toMatrixAlgEquiv b₀).symm a.val)) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

private theorem rationalAction_adjoint (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (P : CM.Polarization.WeightOnePolarization H)
    (a : rationalMatrixAlgebra (Subalgebra.centralizer ℂ (conjugatesOfCircle H b₀))) :
    let D := Subalgebra.centralizer ℂ (conjugatesOfCircle H b₀)
    ∃ a' : rationalMatrixAlgebra D,
      rationalMatrixAction b₀ D a' = polarizationAdjoint P (rationalMatrixAction b₀ D a) := by
  let D := Subalgebra.centralizer ℂ (conjugatesOfCircle H b₀)
  let T := rationalMatrixAction b₀ D a
  let T' := polarizationAdjoint P T
  let M := LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)
  have hM (f : Module.End ℂ (Complexification U)) :
      M f = endomorphismMatrix (b₀.baseChange ℂ) f := by
    ext i j
    exact LinearMap.toMatrixAlgEquiv_apply _ _ _ _
  have ha : M (T.baseChange ℂ) ∈ D := by
    rw [toMatrix_rationalAction]
    exact (rationalMatrixInclusion D a).property
  have ha' : M (T'.baseChange ℂ) ∈ D := by
    rw [hM]
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr
    apply orbitCentralizer_preserved_by_adjoint H b₀ P T
    rw [← hM]
    exact (Subalgebra.mem_centralizer_iff ℂ).mp ha
  have hR : LinearMap.toMatrixAlgEquiv b₀ T' ∈ rationalMatrixAlgebra D := by
    change (algebraMap ℚ ℂ).mapMatrix (LinearMap.toMatrixAlgEquiv b₀ T') ∈ D
    rw [← matrix_baseChange]
    exact ha'
  refine ⟨⟨LinearMap.toMatrixAlgEquiv b₀ T', hR⟩, ?_⟩
  change (LinearMap.toMatrixAlgEquiv b₀).symm (LinearMap.toMatrixAlgEquiv b₀ T') = T'
  rw [AlgEquiv.symm_apply_apply]

private theorem cmProduct_from_diagonal (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (P : CM.Polarization.WeightOnePolarization H) (d : Basis Word ℂ (Complexification U)) (ε : Word → Bool)
    (hTyped : ∀ j, d j ∈ H.signSubspace (ε j))
    (hDiag : let D := Subalgebra.centralizer ℂ (conjugatesOfCircle H b₀)
      ∀ X : Matrix ι ι ℂ, X ∈ D ↔
        let M := (LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm.trans (LinearMap.toMatrixAlgEquiv d)
        M X = Matrix.diagonal (fun j => M X j j)) : Nonempty (HodgeProduct H) := by
  let := H.finiteDimensional
  let D := Subalgebra.centralizer ℂ (conjugatesOfCircle H b₀)
  let R := rationalMatrixAlgebra D
  let ρ := rationalMatrixAction b₀ D
  let ξ := (diagonalCoordinates b₀ d D hDiag).restrictScalars ℚ
  let η := ξ.toAlgHom.comp (rationalMatrixInclusion D)
  have hη : Function.Injective η := ξ.injective.comp (rationalMatrixInclusion_injective D)
  have hComm (a b : R) : a * b = b * a := by
    apply hη
    rw [map_mul, map_mul, mul_comm]
  let rR : Ring R := inferInstance
  let : CommRing R := { rR with mul_comm := hComm }
  obtain ⟨β, hβ, hNonreal⟩ := exists_nonrealDiagonalSplitting H b₀ d ε hTyped D hDiag
    (orbitCentralizer_is_stable H b₀)
  have hStar (x : R) : ∃ y : R, ∀ j, η y j = star (η x j) :=
    diagonalSplitting_conjugation H P b₀ d ε hTyped D hDiag (rationalAction_adjoint H b₀ P) x
  have hChar (f : R →ₐ[ℚ] ℂ) : ∃ j, ∀ a, f a = η a j := by
    obtain ⟨j, hj⟩ := character_eq_coordinate β f
    exact ⟨j, fun a => (hj a).trans (congrFun (hβ a) j)⟩
  have hDim : Module.finrank ℚ U = Module.finrank ℚ R := by
    have hU : Module.finrank ℚ U = Fintype.card Word :=
      (Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := U)).symm.trans (Module.finrank_eq_card_basis d)
    have hR : Module.finrank ℚ R = Fintype.card Word :=
      (Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := R)).symm.trans
        (β.toLinearEquiv.finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℂ))
    exact hU.trans hR.symm
  obtain ⟨C⟩ := exists_CMRegularModel (E := R) ρ (rationalMatrixAction_injective b₀ D) hDim η hη hStar hChar hNonreal
  refine ⟨{ n := C.n, K := C.K, comparison := C.comparison, hodge := fun a => ?_ }⟩
  obtain ⟨s, rfl⟩ := C.algebraFactors.surjective a
  have he : onProduct C.K C.comparison (C.algebraFactors s) = ρ s := by
    apply LinearMap.ext
    intro x
    apply C.comparison.injective
    change C.comparison (C.comparison.symm (C.algebraFactors s * C.comparison x)) = _
    rw [C.comparison.apply_symm_apply, C.intertwines]
  rw [he]
  exact rationalMatrixAction_isHodgeMap H b₀ d ε hTyped D hDiag s

/-- For the exact split cubic tensor comparison, commutativity of all
coefficient conjugates gives an actual regular CM field-product model of
the original nonabstract rational degree-one Hodge structure. -/
theorem cmProduct_of_commuting_orbit (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (P₀ : CM.Polarization.WeightOnePolarization H) (b : Basis Word ℂ (Complexification U)) (active : Fin 3)
    (hTyped : ∀ w, b w ∈ H.signSubspace (decide (w active = 0)))
    (π : GaloisCoeff → Equiv.Perm (Fin 3)) (P : GaloisCoeff → Fin 3 → SL₂)
    (hCoord : ∀ σ g,
      endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation (singleWordBasis b) (transportSplitTensor σ (π σ) (P σ) g)).toLinearMap =
      σ.toRingHom.mapMatrix (endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation (singleWordBasis b) g).toLinearMap))
    (hTransitive : ∀ i, ∃ σ, π σ active = i)
    (hComm : ∀ X ∈ conjugatesOfCircle H b₀, ∀ Y ∈ conjugatesOfCircle H b₀, Commute X Y) :
    Nonempty (HodgeProduct H) := by
  obtain ⟨d, hd, hM⟩ := exists_word_basis_of_commuting_orbit H b₀ b active hTyped π P hCoord hTransitive hComm
  apply cmProduct_from_diagonal H b₀ P₀ d (fun w => decide (w active = 0)) hd
  exact fun X => (Subalgebra.mem_centralizer_iff ℂ).trans (hM X)

#print axioms cmProduct_of_commuting_orbit

private theorem conjugate_orbit_of_commutative_group (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis Word ℂ (Complexification U)) (active : Fin 3)
    (hTyped : ∀ w, b w ∈ H.signSubspace (decide (w active = 0)))
    (π : GaloisCoeff → Equiv.Perm (Fin 3)) (P : GaloisCoeff → Fin 3 → SL₂)
    (hCoord : ∀ σ g,
      endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation (singleWordBasis b) (transportSplitTensor σ (π σ) (P σ) g)).toLinearMap =
      σ.toRingHom.mapMatrix (endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation (singleWordBasis b) g).toLinearMap))
    (hComm : ∀ f ∈ rationalAlgebraicHodgeGroup H b₀, ∀ g ∈ rationalAlgebraicHodgeGroup H b₀, Commute f g) :
    ∀ X ∈ conjugatesOfCircle H b₀, ∀ Y ∈ conjugatesOfCircle H b₀, Commute X Y := by
  let := H.finiteDimensional
  have he (X : Matrix ι ι ℂ) (hX : X ∈ conjugatesOfCircle H b₀) :
      ∃ T ∈ rationalAlgebraicHodgeGroup H b₀, endomorphismMatrix (b₀.baseChange ℂ) T.toLinearMap = X := by
    obtain ⟨⟨σ,z⟩, rfl⟩ := hX
    let w : Fin 3 → SL₂ := Pi.mulSingle active (diagonalUnit z)
    let T := tensorStandardRepresentation (singleWordBasis b) (transportSplitTensor σ (π σ) (P σ) w)
    have hA : tensorStandardRepresentation (singleWordBasis b) w = weightOneEquiv H z :=
      tensorStandardRepresentation_active_eq_weightOneEquiv H (singleWordBasis b) active
        (fun _ v => by simpa using hTyped v) z
    have hx := hCoord σ w
    rw [hA] at hx
    refine ⟨T, ?_, hx⟩
    exact rationalAlgebraicHodgeGroup_mem_of_galois_matrix H b₀ σ (T := weightOneEquiv H z) (S := T)
      (fun i j => congrArg (fun M : Matrix ι ι ℂ => M i j) hx) (weightOneEquiv_mem_rationalAlgebraicHodgeGroup H b₀ z)
  intro X hX Y hY
  obtain ⟨T, hT, rfl⟩ := he X hX
  obtain ⟨S, hS, rfl⟩ := he Y hY
  let M := LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)
  have hM (f : Module.End ℂ (Complexification U)) : M f = endomorphismMatrix (b₀.baseChange ℂ) f := by
    ext i j
    exact LinearMap.toMatrixAlgEquiv_apply _ _ _ _
  rw [← hM, ← hM]
  apply Commute.map _ M
  exact congrArg LinearEquiv.toLinearMap (hComm T hT S hS)

/-- The commutative rational Hodge group gives the actual CM model under
the same cubic word comparison as the noncommutative contraction. -/
theorem cmProduct_of_commutative_cubic {F : Type*} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U) (P₀ : CM.Polarization.WeightOnePolarization H)
    (b : Basis Word ℂ (Complexification U)) (active : Fin 3)
    (hTyped : ∀ w, b w ∈ H.signSubspace (decide (w active = 0)))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (P : GaloisCoeff → Fin 3 → SL₂) (c : GaloisCoeff → ℂ)
    (hWord : ∀ σ w, scalarConjugate ℚ ℂ U σ (b w) =
      c σ • factorwiseAction (singleWordBasis b) (fun l => (P σ l).val)
        (b (w ∘ (embeddingPermutation labels σ).symm)))
    (hc : ∀ f ∈ rationalAlgebraicHodgeGroup H b₀, ∀ g ∈ rationalAlgebraicHodgeGroup H b₀, Commute f g) :
    Nonempty (HodgeProduct H) := by
  let π := embeddingPermutation labels
  have hCoord (σ : GaloisCoeff) (g : Fin 3 → SL₂) :
      endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation (singleWordBasis b) (transportSplitTensor σ (π σ) (P σ) g)).toLinearMap =
      σ.toRingHom.mapMatrix (endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation (singleWordBasis b) g).toLinearMap) :=
    splitTensorSemilinearCoordinates b₀ (singleWordBasis b) σ (π σ) (P σ) (c σ)
      (fun _ w => by simpa using hWord σ w) g
  exact cmProduct_of_commuting_orbit H b₀ P₀ b active hTyped π P hCoord
    (embeddingPermutation_transitive labels active) (conjugate_orbit_of_commutative_group H b₀ b active hTyped π P hCoord hc)

/-- The exact cubic period comparison has two exhaustive branches. The
commutative branch has a regular CM field-product model. The other branch
contains every independent standard factor in the actual Hodge group. -/
theorem cubicHodgeGroup_CM_or_contains_split_factors {F : Type*} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U) (P₀ : CM.Polarization.WeightOnePolarization H)
    (b : Basis Word ℂ (Complexification U)) (active : Fin 3)
    (hTyped : ∀ w, b w ∈ H.signSubspace (decide (w active = 0)))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hReal : ∀ x, (labels active x).im = 0)
    (P : GaloisCoeff → Fin 3 → SL₂) (c : GaloisCoeff → ℂ)
    (hWord : ∀ σ w, scalarConjugate ℚ ℂ U σ (b w) =
      c σ • factorwiseAction (singleWordBasis b) (fun l => (P σ l).val)
        (b (w ∘ (embeddingPermutation labels σ).symm))) :
    Nonempty (HodgeProduct H) ∨
    ∀ g : Fin 3 → SL₂, tensorStandardRepresentation (singleWordBasis b) g ∈ rationalAlgebraicHodgeGroup H b₀ := by
  let π := embeddingPermutation labels
  have hCoord (σ : GaloisCoeff) (g : Fin 3 → SL₂) :
      endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation (singleWordBasis b) (transportSplitTensor σ (π σ) (P σ) g)).toLinearMap =
      σ.toRingHom.mapMatrix (endomorphismMatrix (b₀.baseChange ℂ)
        (tensorStandardRepresentation (singleWordBasis b) g).toLinearMap) :=
    splitTensorSemilinearCoordinates b₀ (singleWordBasis b) σ (π σ) (P σ) (c σ)
      (fun _ w => by simpa using hWord σ w) g
  by_cases hc : ∀ f ∈ rationalAlgebraicHodgeGroup H b₀,
      ∀ g ∈ rationalAlgebraicHodgeGroup H b₀, Commute f g
  · exact Or.inl (cmProduct_of_commutative_cubic H b₀ P₀ b active hTyped labels P c hWord hc)
  · exact Or.inr (tensorStandard_mem_hodge_of_semilinearContraction H b₀ (singleWordBasis b) active
      (fun _ w => by simpa using hTyped w) π P hCoord (embeddingPermutation_conjugation_of_real labels active hReal)
      (embeddingPermutation_transitive labels active) hc)

#print axioms cubicHodgeGroup_CM_or_contains_split_factors
#print axioms cmProduct_of_commutative_cubic

end

end Mumford.HodgeCircle
