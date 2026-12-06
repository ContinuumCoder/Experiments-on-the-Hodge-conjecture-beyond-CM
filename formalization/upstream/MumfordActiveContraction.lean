import MumfordUpstream.MumfordHodgeGroupAction
import Mumford.RankOneTorusContraction
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Applying the torus contraction in the actual rational Hodge group -/

namespace Mumford.HodgeCircle

open Matrix Module Filter Topology
open Mumford.AdjointFactors Mumford.PowerTensorCoordinates Mumford.RankOneTorusContraction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped MatrixGroups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev TupleMatrix := Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
private abbrev SL₂ := SL(2, ℂ)

variable {U ι α : Type*} [AddCommGroup U] [Module ℚ U]
  [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]

omit [Fintype ι] [LinearOrder ι] [DecidableEq α] in
private theorem repr_change_coordinate (b : Basis (α × FactorWord) ℂ (Complexification U))
    (B : Basis ι ℂ (Complexification U)) (v : Complexification U) (i : ι) :
    B.repr v i = ∑ s : α × FactorWord, b.repr v s * B.repr (b s) i := by
  have h := congrArg (fun v => B.repr v i) (b.sum_repr v)
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] using h.symm

omit [Fintype ι] [LinearOrder ι] in
private theorem continuous_factorwise_coordinate (b : Basis (α × FactorWord) ℂ (Complexification U))
    (B : Basis ι ℂ (Complexification U)) (i j : ι) :
    Continuous (fun A : TupleMatrix => endomorphismMatrix B (factorwiseAction b A) i j) := by
  have h : (fun A : TupleMatrix => endomorphismMatrix B (factorwiseAction b A) i j) =
      fun A => ∑ s : α × FactorWord,
        (∑ y : FactorWord, (∏ l : Fin 3, A l (s.2 l) (y l)) * b.repr (B j) (s.1, y)) * B.repr (b s) i := by
    funext A
    unfold endomorphismMatrix
    rw [repr_change_coordinate b]
    apply Finset.sum_congr rfl
    rintro ⟨s, w⟩ _
    rw [factorwiseAction_repr]
    rfl
  rw [h]
  apply continuous_finsetSum
  intro s _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetSum
  intro y _
  apply Continuous.mul _ continuous_const
  exact continuous_finsetProd _ fun l _ => (continuous_apply (y l)).comp
    ((continuous_apply (s.2 l)).comp (continuous_apply l))

omit [Fintype ι] [LinearOrder ι] in
private theorem continuous_polynomial_in_factorwise_coordinates
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (B : Basis ι ℂ (Complexification U))
    (f : MvPolynomial (ι × ι) ℚ) :
    Continuous fun A : TupleMatrix => MvPolynomial.eval₂Hom (algebraMap ℚ ℂ)
      (fun ij => endomorphismMatrix B (factorwiseAction b A) ij.1 ij.2) f := by
  let coordinates (A : TupleMatrix) (ij : ι × ι) :=
    endomorphismMatrix B (factorwiseAction b A) ij.1 ij.2
  have hcoordinates : Continuous coordinates :=
    continuous_pi fun ij => continuous_factorwise_coordinate b B ij.1 ij.2
  have heval := (MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap ℚ ℂ) f)).comp hcoordinates
  simpa only [Function.comp_def, MvPolynomial.eval_map, MvPolynomial.coe_eval₂Hom, coordinates] using heval

/-- The actual split tensor preimage is closed in the entrywise topology
on three matrix factors. Its equations are the determinants and the
rational equations of the actual algebraic Hodge group. -/
theorem splitStandardPreimage_matrixClosed (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) :
    IsClosed ((fun g : Fin 3 → SL₂ => fun i => (g i).val) '' (splitStandardPreimage H b₀ b : Set (Fin 3 → SL₂))) := by
  let := H.finiteDimensional
  let B := b₀.baseChange ℂ
  obtain ⟨P, hP⟩ := rationalAlgebraicHodgeGroup_isRationalAlgebraic H b₀
  let qfun (f : MvPolynomial (ι × ι) ℚ) (A : TupleMatrix) : ℂ :=
    MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij => endomorphismMatrix B (factorwiseAction b A) ij.1 ij.2) f
  let E : Set (TupleMatrix) := ⋂ i : Fin 3, {A | det (A i) = 1}
  let R : Set (TupleMatrix) := ⋂ f : P, {A | qfun f.val A = 0}
  have hE : IsClosed E := isClosed_iInter fun i => by
    have hc : Continuous (fun A : TupleMatrix => det (A i)) := by fun_prop
    exact isClosed_eq hc continuous_const
  have hR : IsClosed R := isClosed_iInter fun f =>
    isClosed_eq (continuous_polynomial_in_factorwise_coordinates b B f.val) continuous_const
  have he : ((fun g : Fin 3 → SL₂ => fun i => (g i).val) ''
      (splitStandardPreimage H b₀ b : Set (Fin 3 → SL₂))) = E ∩ R := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩
      change tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀ at hg
      refine ⟨Set.mem_iInter.mpr fun i => (g i).property, Set.mem_iInter.mpr fun f => ?_⟩
      exact (hP _).1 hg f.val f.property
    · rintro ⟨hE, hR⟩
      let g (i : Fin 3) : SL₂ := ⟨A i, Set.mem_iInter.mp hE i⟩
      refine ⟨g, ?_, rfl⟩
      change tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀
      apply (hP _).2
      intro f hf
      exact Set.mem_iInter.mp hR ⟨f, hf⟩
  rw [he]
  exact hE.inter hR

private theorem activeDiagonal_mem_splitStandardPreimage (H : WeightOneHodgeStructure U)
    (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0))) (z : ℂˣ) :
    Pi.mulSingle active (diagonalUnit z) ∈ splitStandardPreimage H b₀ b := by
  let := H.finiteDimensional
  change tensorStandardRepresentation b (Pi.mulSingle active (diagonalUnit z)) ∈ rationalAlgebraicHodgeGroup H b₀
  have he := tensorStandardRepresentation_active_eq_weightOneEquiv H b active hBasis z
  change tensorStandardRepresentation b (Pi.mulSingle active (diagonalUnit z)) = weightOneEquiv H z at he
  rw [he]
  exact weightOneEquiv_mem_rationalAlgebraicHodgeGroup H b₀ z

/-- A mixed row in the active projection of the actual split Hodge group,
along with the real conjugation formula in the chosen tensor basis, gives
the full supported active group. No surjectivity of the projection is assumed. -/
theorem activeSupportedGroup_top_of_mixedHodge (H : WeightOneHodgeStructure U)
    (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0)))
    (hFlip : ∀ a : SL₂, Pi.mulSingle active a ∈ splitStandardPreimage H b₀ b →
      Pi.mulSingle active (conjugateAndSwap a) ∈ splitStandardPreimage H b₀ b)
    (hMixed : ∃ g ∈ splitStandardPreimage H b₀ b,
      (g active).val 1 0 * (g active).val 1 1 ≠ 0 ∨ (g active).val 0 0 * (g active).val 0 1 ≠ 0) :
    supportedGroup (splitStandardPreimage H b₀ b) active = ⊤ :=
  supportedGroup_top_of_mixed_projection (splitStandardPreimage H b₀ b) active
    (splitStandardPreimage_matrixClosed H b₀ b) (activeDiagonal_mem_splitStandardPreimage H b₀ b active hBasis)
    hFlip hMixed

/-- Rational equations supply preservation of the actual split group
under the line-swapping conjugation when the chosen coordinate matrices
obey the real conjugation formula. -/
theorem activeConjugate_mem_of_realCoordinates (H : WeightOneHodgeStructure U)
    (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (a : SL₂)
    (hCoord : ∀ i j,
      endomorphismMatrix (b₀.baseChange ℂ)
          (tensorStandardRepresentation b (Pi.mulSingle active (conjugateAndSwap a))).toLinearMap i j =
        star (endomorphismMatrix (b₀.baseChange ℂ)
          (tensorStandardRepresentation b (Pi.mulSingle active a)).toLinearMap i j))
    (ha : Pi.mulSingle active a ∈ splitStandardPreimage H b₀ b) :
    Pi.mulSingle active (conjugateAndSwap a) ∈ splitStandardPreimage H b₀ b := by
  let := H.finiteDimensional
  change tensorStandardRepresentation b (Pi.mulSingle active a) ∈ rationalAlgebraicHodgeGroup H b₀ at ha
  change tensorStandardRepresentation b (Pi.mulSingle active (conjugateAndSwap a)) ∈ rationalAlgebraicHodgeGroup H b₀
  exact rationalAlgebraicHodgeGroup_mem_of_galois_matrix H b₀ (Complex.conjAe.restrictScalars ℚ) hCoord ha

/-- The concrete torus contraction replaces assumed surjectivity of the
active projection by one mixed-row witness and the real coordinate identity.
The descent action transporting the three factors is still explicit. -/
theorem tensorStandard_mem_hodge_of_mixedCoordinates (H : WeightOneHodgeStructure U)
    (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0)))
    (hCoord : ∀ (a : SL₂) i j,
      endomorphismMatrix (b₀.baseChange ℂ)
          (tensorStandardRepresentation b (Pi.mulSingle active (conjugateAndSwap a))).toLinearMap i j =
        star (endomorphismMatrix (b₀.baseChange ℂ)
          (tensorStandardRepresentation b (Pi.mulSingle active a)).toLinearMap i j))
    (hMixed : ∃ g ∈ splitStandardPreimage H b₀ b,
      (g active).val 1 0 * (g active).val 1 1 ≠ 0 ∨ (g active).val 0 0 * (g active).val 0 1 ≠ 0)
    (hTransport : let G := (splitStandardPreimage H b₀ b).map (projectiveProduct ℂ)
      ∀ i, ∃ (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → PSL(2, ℂ) ≃* PSL(2, ℂ)), σ active = i ∧
        ∀ v ∈ G, (fun j => e j (v (σ.symm j))) ∈ G)
    (g : Fin 3 → SL₂) : tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀ := by
  let K := splitStandardPreimage H b₀ b
  let G := K.map (projectiveProduct ℂ)
  have hSup : supportedGroup K active = ⊤ :=
    activeSupportedGroup_top_of_mixedHodge H b₀ b active hBasis
      (fun a => activeConjugate_mem_of_realCoordinates H b₀ b active a (hCoord a)) hMixed
  have hProj : Function.Surjective (fun h : G => h.val active) := by
    intro z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    let w : Fin 3 → SL₂ := Pi.mulSingle active a
    have hw : w ∈ K := by
      change a ∈ supportedGroup K active
      rw [hSup]
      exact Subgroup.mem_top a
    exact ⟨⟨projectiveProduct ℂ w, Subgroup.mem_map_of_mem _ hw⟩, by simp [projectiveProduct, w]⟩
  exact tensorStandardRepresentation_mem_hodge_group_of_typedBasis H b₀ b active hBasis hProj hTransport g

#print axioms splitStandardPreimage_matrixClosed
#print axioms activeSupportedGroup_top_of_mixedHodge
#print axioms tensorStandard_mem_hodge_of_mixedCoordinates

end

end Mumford.HodgeCircle
