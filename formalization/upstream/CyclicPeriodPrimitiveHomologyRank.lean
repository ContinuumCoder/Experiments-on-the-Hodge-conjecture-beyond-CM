import MumfordUpstream.CyclicPeriodPrimitiveBettiRank
import MumfordUpstream.CyclicPeriodHomologyCharacter
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Equalizer

/-! The deck characters in compact Betti cohomology and the rationally
defined compact singular homology have the same rank. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField Module
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open EvaluationNaturality UniversalCoefficient
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

private theorem finrank_ker_intertwined {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] (e : U ≃ₗ[ℂ] V) (S : End ℂ U) (T : End ℂ V)
    (h : ∀ x, e (S x) = T (e x)) : finrank ℂ S.ker = finrank ℂ T.ker := by
  let f : S.ker →ₗ[ℂ] T.ker := (e.toLinearMap.comp S.ker.subtype).codRestrict T.ker (fun x => by
    change T (e x.val) = 0
    rw [← h, show S x.val = 0 from x.property, map_zero])
  have hi : Function.Injective f := fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := e.surjective y.val
    have hx' : S x = 0 := by
      apply e.injective
      rw [h, hx, show T y.val = 0 from y.property, map_zero]
    exact ⟨⟨x,hx'⟩, Subtype.ext hx⟩
  exact (LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq

private theorem finrank_ker_dual {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (T : End ℂ U) : finrank ℂ T.dualMap.ker = finrank ℂ T.ker := by
  have h₁ := T.finrank_range_add_finrank_ker
  have h₂ := T.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h₂
  omega

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := compactPeriodVariety b p hp
private abbrev H := compactPeriodRationalH1 b p hp
private abbrev U := (X b p hp).rationalCohomology 1

private abbrev UCT : U b p hp ≃ₗ[ℚ] Module.Dual ℚ (H b p hp) :=
  singularUniversalCoefficientEquiv (schemePointSpace (compactPeriodOver b p hp)) 1

private theorem compactPeriodRationalHomology_finiteDimensional : FiniteDimensional ℚ (H b p hp) := by
  let : FiniteDimensional ℚ (U b p hp) := rationalCohomology_finiteDimensional (X b p hp) 1
  let : FiniteDimensional ℚ (Module.Dual ℚ (H b p hp)) :=
    FiniteDimensional.of_surjective (UCT b p hp).toLinearMap (UCT b p hp).surjective
  exact (Module.finite_dual_iff ℚ).mp inferInstance

private def compactPeriodBettiDualEquiv :
    compactPeriodBettiH1 b p hp ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℚ] H b p hp) := by
  let : FiniteDimensional ℚ (H b p hp) := compactPeriodRationalHomology_finiteDimensional b p hp
  exact (bettiComplexificationEquiv (X b p hp) 1).symm.trans
    (((UCT b p hp).baseChange ℚ ℂ _ _).trans
      (TensorProduct.isBaseChange (R := ℚ) (S := ℂ) (M := (H b p hp : Type))).toDualBaseChange)

private theorem compactPeriodBettiDualEquiv_tmul (s t : ℂ) (x : U b p hp) (y : H b p hp) :
    compactPeriodBettiDualEquiv b p hp (bettiComplexificationEquiv (X b p hp) 1 (s ⊗ₜ[ℚ] x)) (t ⊗ₜ[ℚ] y) =
      t * (s * algebraMap ℚ ℂ (UCT b p hp x y)) := by
  let : FiniteDimensional ℚ (H b p hp) := compactPeriodRationalHomology_finiteDimensional b p hp
  let B := bettiComplexificationEquiv (X b p hp) 1
  let hBC := TensorProduct.isBaseChange (R := ℚ) (S := ℂ) (M := (H b p hp : Type))
  let C := hBC.toDualBaseChange
  change C (((UCT b p hp).baseChange ℚ ℂ _ _) (B.symm (B (s ⊗ₜ[ℚ] x)))) (t ⊗ₜ[ℚ] y) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul,
    show (t ⊗ₜ[ℚ] y) = t • (1 ⊗ₜ[ℚ] y) by simp [TensorProduct.smul_tmul'], map_smul]
  exact congrArg (fun a : ℂ => t * a) (hBC.toDualBaseChange_tmul s (UCT b p hp x) y)

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev pullbackQ : End ℚ (U b p hp) :=
  (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 (compactPeriodDeckOver b p hp ζ hζ).hom).hom

private abbrev pushforwardQ : End ℚ (H b p hp) :=
  (singularHomologyPushforward (R := ℚ) (compactPeriodDeckPointMap b p hp ζ hζ) 1).hom

private abbrev pullbackC : End ℂ (compactPeriodBettiH1 b p hp) :=
  (compactPeriodBettiH1Deck b p hp ζ hζ).hom.hom

private abbrev pushforwardC : End ℂ (ℂ ⊗[ℚ] H b p hp) :=
  (pushforwardQ b p hp ζ hζ).baseChange ℂ

private theorem compactPeriodBettiDualEquiv_deck
    (x : compactPeriodBettiH1 b p hp) :
    compactPeriodBettiDualEquiv b p hp (pullbackC b p hp ζ hζ x) =
      (pushforwardC b p hp ζ hζ).dualMap (compactPeriodBettiDualEquiv b p hp x) := by
  let B := bettiComplexificationEquiv (X b p hp) 1
  let C := compactPeriodBettiDualEquiv b p hp
  let S := pullbackC b p hp ζ hζ
  let T := pushforwardC b p hp ζ hζ
  let R := pullbackQ b p hp ζ hζ
  let P := pushforwardQ b p hp ζ hζ
  obtain ⟨u, rfl⟩ := B.surjective x
  have hB (u : ℂ ⊗[ℚ] U b p hp) : S (B u) = B (R.baseChange ℂ u) :=
    (complexification_pullback (V := X b p hp) (W := X b p hp) (compactPeriodDeckOver b p hp ζ hζ).hom 1 u).symm
  change C (S (B u)) = T.dualMap (C (B u))
  rw [hB]
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul s x =>
    apply LinearMap.ext
    intro v
    change C (B (R.baseChange ℂ (s ⊗ₜ[ℚ] x))) v = C (B (s ⊗ₜ[ℚ] x)) (T v)
    induction v using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul t y =>
      change C (B (R.baseChange ℂ (s ⊗ₜ[ℚ] x))) (t ⊗ₜ[ℚ] y) =
        C (B (s ⊗ₜ[ℚ] x)) (P.baseChange ℂ (t ⊗ₜ[ℚ] y))
      simp only [LinearMap.baseChange_tmul, C, B, compactPeriodBettiDualEquiv_tmul]
      have hn : UCT b p hp (R x) = (UCT b p hp x).comp P := singularUniversalCoefficientEquiv_naturality (F := ℚ)
        (compactPeriodDeckPointMap b p hp ζ hζ) 1 x
      have hy : UCT b p hp (R x) y = UCT b p hp x (P y) := LinearMap.congr_fun hn y
      rw [hy]

/-- The complexified rational homology of the curve has the same dimension
in each deck character as its actual complex Betti cohomology. -/
theorem compactPeriod_complexifiedHomology_deck_eigen_finrank (c : ℂ) :
    finrank ℂ ((pushforwardC b p hp ζ hζ - c • LinearMap.id).ker) =
      finrank ℂ (compactPeriodDeckEigenspace b p hp ζ hζ c) := by
  let : FiniteDimensional ℚ (H b p hp) := compactPeriodRationalHomology_finiteDimensional b p hp
  let T := pushforwardC b p hp ζ hζ
  let S := pullbackC b p hp ζ hζ
  let C := compactPeriodBettiDualEquiv b p hp
  let M := T - c • LinearMap.id
  have hDual : M.dualMap = T.dualMap - c • LinearMap.id := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (T x - c • x) = f (T x) - c • f x
    simp
  have hEq : finrank ℂ ((S - c • LinearMap.id).ker) = finrank ℂ M.dualMap.ker := by
    apply finrank_ker_intertwined C
    intro x
    rw [hDual]
    change C (S x - c • x) = T.dualMap (C x) - c • C x
    rw [map_sub, map_smul, compactPeriodBettiDualEquiv_deck b p hp ζ hζ x]
  exact (finrank_ker_dual M).symm.trans hEq.symm

#print axioms compactPeriod_complexifiedHomology_deck_eigen_finrank

def compactPeriodScalarHomologyEigenspace (K : Subfield ℂ) (z c : K)
    (hz : (z : ℂ) ^ b.coverDegree = 1) : Submodule K (compactPeriodScalarH1 K b p hp) :=
  (compactPeriodHomologyDeck K b p hp z hz - c • LinearMap.id).ker

/-- Character ranks of the rational compact homology extended to any
coefficient subfield agree with the corresponding native Betti ranks. -/
theorem compactPeriod_scalarHomology_deck_eigen_finrank (K : Subfield ℂ) (z c : K)
    (hz : (z : ℂ) ^ b.coverDegree = 1) :
    finrank K (compactPeriodScalarHomologyEigenspace b p hp K z c hz) =
      finrank ℂ (compactPeriodDeckEigenspace b p hp z hz c) := by
  let : FiniteDimensional ℚ (H b p hp) := compactPeriodRationalHomology_finiteDimensional b p hp
  let P := pushforwardQ b p hp z hz
  let L := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ K ℂ ℂ (H b p hp)
  let M : End K (compactPeriodScalarH1 K b p hp) := P.baseChange K - c • LinearMap.id
  let N : End ℂ (ℂ ⊗[ℚ] H b p hp) := P.baseChange ℂ - (c : ℂ) • LinearMap.id
  have hL (x : ℂ ⊗[K] compactPeriodScalarH1 K b p hp) :
      L ((M.baseChange ℂ) x) = N (L x) := by
    have hT : L ((P.baseChange K).baseChange ℂ x) = P.baseChange ℂ (L x) := by
      have he := TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange ℚ K ℂ (M := ℂ) P
      exact (LinearMap.congr_fun he x).symm
    rw [show M.baseChange ℂ = (P.baseChange K).baseChange ℂ - c • LinearMap.id by
      simp [M, LinearMap.baseChange_sub, LinearMap.baseChange_smul]]
    have hs : L (c • x) = (c : ℂ) • L x := (L.restrictScalars K).map_smul c x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, hT, hs, N]
  have hker : (M.baseChange ℂ).ker = (M.ker.subtype.baseChange ℂ).range :=
    Module.Flat.ker_lTensor_eq ℂ ℂ M
  have hinj : Function.Injective (M.ker.subtype.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap M.ker.subtype Subtype.val_injective
  have hEq := finrank_ker_intertwined L (M.baseChange ℂ) N hL
  let : Module.Free K M.ker := Module.Free.of_basis (Basis.ofVectorSpace K M.ker)
  rw [hker, LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange (R := ℂ) (S := K) (M' := M.ker)] at hEq
  exact hEq.trans (compactPeriod_complexifiedHomology_deck_eigen_finrank b p hp z hz c)

#print axioms compactPeriod_scalarHomology_deck_eigen_finrank

private theorem exists_basis_fin_six_of_independent {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (E : Submodule K W) (v : Fin 6 → W) (hv : LinearIndependent K v)
    (he : ∀ i, v i ∈ E) (hRank : finrank K E ≤ 6) :
    ∃ B : Basis (Fin 6) K E, ∀ i, (B i).val = v i := by
  let w (i : Fin 6) : E := ⟨v i, he i⟩
  have hi : LinearIndependent K w := LinearIndependent.of_comp E.subtype hv
  have hLower := hi.fintype_card_le_finrank
  have hd : Fintype.card (Fin 6) = finrank K E := le_antisymm hLower (by simpa using hRank)
  let B := basisOfLinearIndependentOfCardEqFinrank hi hd
  refine ⟨B, fun i => ?_⟩
  change (B i).val = (w i).val
  rw [show B i = w i from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi hd) i]

/-- Six independent primitive homology classes give a basis whenever
the corresponding Betti character has dimension at most six. -/
theorem exists_compactPeriod_inverseHomologyBasis (K : Subfield ℂ) (z : K)
    (hz : (z : ℂ) ^ b.coverDegree = 1) (v : Fin 6 → compactPeriodScalarH1 K b p hp)
    (hv : LinearIndependent K v) (he : ∀ i, compactPeriodHomologyDeck K b p hp z hz (v i) = z⁻¹ • v i)
    (hRank : finrank ℂ (compactPeriodDeckEigenspace b p hp z hz (z : ℂ)⁻¹) ≤ 6) :
    ∃ B : Basis (Fin 6) K (compactPeriodScalarHomologyEigenspace b p hp K z z⁻¹ hz),
      ∀ i, (B i).val = v i := by
  let : FiniteDimensional ℚ (H b p hp) := compactPeriodRationalHomology_finiteDimensional b p hp
  let : FiniteDimensional K (compactPeriodScalarH1 K b p hp) :=
    Module.Finite.of_basis ((Module.finBasis ℚ (H b p hp)).baseChange K)
  let E := compactPeriodScalarHomologyEigenspace b p hp K z z⁻¹ hz
  have hdim : finrank K E = finrank ℂ (compactPeriodDeckEigenspace b p hp z hz (z : ℂ)⁻¹) := by
    rw [← Subfield.coe_inv]
    exact compactPeriod_scalarHomology_deck_eigen_finrank b p hp K z z⁻¹ hz
  exact exists_basis_fin_six_of_independent E v hv (fun i => sub_eq_zero.mpr (he i)) (hdim.trans_le hRank)

#print axioms exists_compactPeriod_inverseHomologyBasis

end

end MumfordUpstream.CyclicPeriodCompactCurve
