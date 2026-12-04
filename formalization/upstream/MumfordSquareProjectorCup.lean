import MumfordUpstream.MumfordSquareOperatorComparison
import MumfordUpstream.MumfordSquareGalois

/-! # The exceptional projectors as actual cup classes on the abelian square -/

namespace Mumford.MumfordSquare

open CategoryTheory Module
open OAI.AlgebraicGeometry OAI.AlgebraicTopology Products.CupCohomology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open Mumford.Contractions Mumford.FactorGauge Mumford.ProjectorGalois
open Mumford.ExternalCupKoszul Mumford.ActualDivisorSquare Mumford.ExteriorTensor
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord)
open Mumford.ExteriorInvariants Mumford.BalancedInvariants Mumford.SlotInvariants
open Mumford.MixedKunnethCoefficientCup
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type*} [Field K] [Algebra ℚ K]

private abbrev P (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver
private abbrev X (A : AbelianVariety) := TopCat.of (P A × P A)

/-- The split degree-one basis in the Boolean order used in the contractions. -/
def booleanSplitBasis (A : AbelianVariety) (b : Basis FactorWord K (extendedH1 K A))
    (w : WeightOneWord) : extendedH1 K A := b (fun l => if w l then 1 else 0)

private theorem booleanSlot_eq (a : FourfoldWord) (j : Fin 2) :
    (fun l : Fin 3 => if (![ (pairAt (exteriorWordIndex a) l).1,
                            (pairAt (exteriorWordIndex a) l).2 ] : Fin 2 → Bool) j then (1 : Fin 2) else 0) =
      fun l => a l j := by
  have h (i : Fin 2) : (if decide (i = 1) then (1 : Fin 2) else 0) = i := by
    fin_cases i <;> rfl
  funext l
  fin_cases l <;> fin_cases j <;> exact h _

private theorem reindex_productGram :
    reindexExterior (Contractions.extendCoefficients (K := K) productGram) = (gramMatrix : FourfoldMatrix K) := by
  ext x y
  let v (i : Fin 2) : Plane ℚ := if decide (i = 1) then (0, 1) else (1, 0)
  have hv (i j : Fin 2) : algebraMap ℚ K (omega (v i) (v j)) = omegaMatrix i j := by
    fin_cases i <;> fin_cases j <;> norm_num [v, omega, omegaMatrix]
  have hg : productGram (exteriorWordIndex x) (exteriorWordIndex y) =
      ∏ l : Fin 3, ∏ j : Fin 2, omega (v (x l j)) (v (y l j)) := by
    rw [Fin.prod_univ_three]
    simp only [Fin.prod_univ_two]
    rfl
  change algebraMap ℚ K (productGram (exteriorWordIndex x) (exteriorWordIndex y)) = _
  rw [hg, map_prod, gramMatrix, tensorPower]
  apply Finset.prod_congr rfl
  intro l _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _ => hv _ _)

private theorem lowered_projector_entry (i : Fin 3) (x y : FourfoldWord) :
    ((gramMatrix : FourfoldMatrix K) * reindexExteriorLinear
      (Contractions.extendCoefficients (K := K) (exceptionalProjector i))) x y =
      algebraMap ℚ K ((productGram * exceptionalProjector i) (exteriorWordIndex x) (exteriorWordIndex y)) := by
  let G := Contractions.extendCoefficients (K := K) productGram
  let P := Contractions.extendCoefficients (K := K) (exceptionalProjector i)
  have h : reindexExterior (G * P) = reindexExterior G * reindexExterior P :=
    (Matrix.reindexAlgEquiv K K exteriorWordIndex.symm).map_mul G P
  have hm : Contractions.extendCoefficients (K := K) (productGram * exceptionalProjector i) = G * P :=
    Matrix.map_mul
  have he : (gramMatrix : FourfoldMatrix K) * reindexExterior P =
      reindexExterior (Contractions.extendCoefficients (productGram * exceptionalProjector i)) := by
    rw [← reindex_productGram (K := K), hm]
    exact h.symm
  exact congrArg (fun M : FourfoldMatrix K => M x y) he

/-- The scheme projections give the same degree-two external product as the
inverse of the actual ordered-point comparison. -/
theorem nativeSquareExternal22_eq_projectionCup (A : AbelianVariety) :
    nativeSquareExternal22 A = externalCup (firstProjection A) (secondProjection A) 2 2 := by
  apply LinearMap.ext
  intro z
  change Cohomology.Singular.Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
    (nativeSquarePointIso A).inv 4 (externalCup (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd 2 2 z) = _
  exact externalCup_pullback (TopCat.prodFst : X A ⟶ P A) TopCat.prodSnd (nativeSquarePointIso A).inv 2 2 z

private theorem bilinearBaseChange_tmul {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ U] [Module ℚ V] [Module ℚ W] (F : U →ₗ[ℚ] V →ₗ[ℚ] W)
    (a b : K) (u : U) (v : V) :
    extendBilinear F (a ⊗ₜ[ℚ] u) (b ⊗ₜ[ℚ] v) = (a * b) ⊗ₜ[ℚ] F u v := by
  simp only [extendBilinear, TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    TensorProduct.lift.tmul]

private theorem coefficientCup_agrees (A : AbelianVariety) (u v : extendedH1 K A) :
    extendBilinear (singularCohomologyCup (R := ℚ) (P A) 1 1) u v = coefficientBettiCup K (P A) 1 1 u v := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b y => rw [bilinearBaseChange_tmul, coefficientBettiCup_tmul]

private theorem squareExternal_agrees (A : AbelianVariety)
    (u v : K ⊗[ℚ] A.variety.rationalCohomology 2) :
    extendBilinear (TensorProduct.curry (externalCup (firstProjection A) (secondProjection A) 2 2)) u v =
      squareExternal22OverField K A (u ⊗ₜ[K] v) := by
  simp only [squareExternal22OverField, nativeSquareExternal22_eq_projectionCup, extendBilinear,
    TensorProduct.curry_apply, LinearMap.comp_apply]
  rfl

/-- Lowering the exceptional operator with the split product form gives
exactly its polarized cup class on the scheme square. -/
theorem squareOperatorComparison_exceptional (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A)) (i : Fin 3) :
    squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (exceptionalProjector i)) =
      projectorCupClass (firstProjection A) (secondProjection A) (booleanSplitBasis A b) i := by
  let L := abelianScalarExterior (K := K) C 2 b₀
  simp only [squareOperatorComparison, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    MixedDivisorSquare.exteriorPairOfMatrix_basis_expansion,
    map_sum, map_smul, TensorProduct.map_tmul, LinearEquiv.coe_coe, projectorCupClass_coordinates]
  symm
  refine Fintype.sum_equiv exteriorWordIndex.symm _ _ (fun a => ?_)
  refine Fintype.sum_equiv exteriorWordIndex.symm _ _ (fun d => ?_)
  obtain ⟨x, rfl⟩ := exteriorWordIndex.surjective a
  obtain ⟨y, rfl⟩ := exteriorWordIndex.surjective d
  simp only [Equiv.symm_apply_apply]
  rw [lowered_projector_entry]
  let w (a : FourfoldWord) (j : Fin 2) : extendedH1 K A := b (fun l => a l j)
  have hword (a : FourfoldWord) (j : Fin 2) :
      booleanSplitBasis A b (fun l => (![ (pairAt (exteriorWordIndex a) l).1,
                                         (pairAt (exteriorWordIndex a) l).2 ] : Fin 2 → Bool) j) = w a j :=
    congrArg b (booleanSlot_eq a j)
  have hwed (a : FourfoldWord) : L (exteriorPower.ιMulti K 2 (w a)) =
      coefficientBettiCup K (P A) 1 1 (w a 0) (w a 1) := by
    have h : (![w a 0, w a 1] : Fin 2 → extendedH1 K A) = w a := by
      funext j
      fin_cases j <;> rfl
    rw [coefficientBettiCup_eq_wedge C b₀, h]
  rw [hword x 0, hword x 1, hword y 0, hword y 1, squareExternal_agrees,
    coefficientCup_agrees, coefficientCup_agrees]
  change _ = _ • squareExternal22OverField K A ((L (exteriorPower.ιMulti K 2 (w x))) ⊗ₜ[K]
    L (exteriorPower.ιMulti K 2 (w y)))
  rw [hwed, hwed]

/-- A nonzero rational mixed polarization cancels the squared determinant
multiplier in the exact Betti comparison. -/
theorem scaledSquareOperatorComparison_exceptional_conjugate (A : AbelianVariety) {idx : Type*} [LinearOrder idx]
    {H : HodgeOne A} (C : CupComparison A H) (b₀ : Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A)) (c : K) (τ : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3))
    (M : Fin 3 → FactorMatrix K)
    (hword : ∀ w, scalarConjugate ℚ K (A.variety.rationalCohomology 1) τ (booleanSplitBasis A b w) =
      gaugeWeightOne (booleanSplitBasis A b) M (w ∘ σ.symm))
    (p : (square A).rationalCohomology 2) (hp : (1 : K) ⊗ₜ[ℚ] p ≠ 0)
    (hpol : c • polarizationCupClass (firstProjection A) (secondProjection A) (booleanSplitBasis A b) =
      (1 : K) ⊗ₜ[ℚ] p) (i : Fin 3) :
    scalarConjugate ℚ K ((square A).rationalCohomology 4) τ
        (c ^ 2 • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (exceptionalProjector i))) =
      c ^ 2 • squareOperatorComparison K A C b₀ b (Contractions.extendCoefficients (exceptionalProjector (σ i))) := by
  let compare : Mumford.ExceptionalComparison.SplitMatrix K →ₗ[K] K ⊗[ℚ] (square A).rationalCohomology 4 :=
    c ^ 2 • squareOperatorComparison K A C b₀ b
  have hcomp (j : Fin 3) : compare (Contractions.extendCoefficients (exceptionalProjector j)) =
      (algebraMap ℚ K 1 * c ^ 2) • projectorCupClass (firstProjection A) (secondProjection A) (booleanSplitBasis A b) j := by
    simp only [compare, LinearMap.smul_apply, squareOperatorComparison_exceptional, map_one, one_mul]
  have h := comparison_projectors_conjugate_of_rational_polarization (firstProjection A) (secondProjection A)
    (booleanSplitBasis A b) compare 1 c hcomp τ σ M hword p hp hpol i
  simpa only [compare, LinearMap.smul_apply] using h

#print axioms nativeSquareExternal22_eq_projectionCup
#print axioms squareOperatorComparison_exceptional
#print axioms scaledSquareOperatorComparison_exceptional_conjugate

end

end Mumford.MumfordSquare
