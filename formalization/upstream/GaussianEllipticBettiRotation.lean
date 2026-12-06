import MumfordUpstream.GaussianEllipticGlobalRotation
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BilinearRational
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import MumfordUpstream.ComplexSpanningInvariance

/-! The square of the actual Gaussian rotation on rational elliptic cohomology. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Module TopologicalSpace
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BilinearRational.CM.Construction
open WeightOne.CM
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev X := compactCurve .E₀
private abbrev V := compactAuxiliaryVariety .E₀
private abbrev H := V.rationalCohomology 1

private theorem rationalSquareOfRotation {U : Type} [AddCommGroup U] [Module ℚ U]
    (hU : finrank ℚ U = 2) (T : End ℚ U) (u : Complexification U)
    (hu₀ : u ≠ 0) (hu : T.baseChange ℂ u = -Complex.I • u) : T * T = -1 := by
  let J := coefficientConjugation U
  let M : End ℂ (Complexification U) := T.baseChange ℂ
  have hJ₀ : J u ≠ 0 := by
    intro h
    apply hu₀
    have he := congrArg J h
    rw [show J (J u) = u from coefficientConjugation_involutive U u,map_zero] at he
    exact he
  have hJ (x : Complexification U) : M (J x) = J (M x) := by
    induction x using TensorProduct.inductionOn with
    | tmul z v => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  have hv : M (J u) = Complex.I • J u := by
    rw [hJ,show M u = -Complex.I • u from hu]
    exact (coefficientConjugation_complex_smul (-Complex.I) u).trans
      (by simp [J])
  let a : Fin 2 → Complexification U := ![u,J u]
  let c : Fin 2 → ℂ := ![-Complex.I,Complex.I]
  have hc : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h := congrArg Complex.im hij
      norm_num [c] at h
  have ha (i : Fin 2) : M.HasEigenvector (c i) (a i) := by
    fin_cases i
    · exact ⟨(Module.End.mem_eigenspace_iff).mpr hu,hu₀⟩
    · exact ⟨(Module.End.mem_eigenspace_iff).mpr hv,hJ₀⟩
  have hLI := M.eigenvectors_linearIndependent' c hc a ha
  let F := Fintype.linearCombination ℂ a
  have hFin : finrank ℂ (Complexification U) = 2 :=
    (Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := U)).trans hU
  let : FiniteDimensional ℂ (Complexification U) := Module.finite_of_finrank_pos (by rw [hFin]; decide)
  have hF : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank ℂ (Fin 2 → ℂ) = finrank ℂ (Complexification U) by simp [hFin])).mp
      (linearIndependent_iff_injective_fintypeLinearCombination.mp hLI)
  have hSq (x : Complexification U) : M (M x) = -x := by
    obtain ⟨v,rfl⟩ := hF x
    change M (M (∑ i, v i • a i)) = -(∑ i, v i • a i)
    simp only [map_sum,map_smul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_neg, (ha i).apply_eq_smul, map_smul, (ha i).apply_eq_smul, smul_smul]
    have hci : c i * c i = -1 := by
      fin_cases i <;> simp [c,Complex.I_mul_I]
    rw [smul_smul,mul_assoc,hci,← smul_smul,neg_one_smul]
  apply LinearMap.ext
  intro x
  change T (T x) = -x
  apply sub_eq_zero.mp
  apply (MumfordUpstream.ComplexSpanningInvariance.one_tmul_eq_zero_iff _).mp
  rw [TensorProduct.tmul_sub]
  apply sub_eq_zero.mpr
  have h := hSq ((1 : ℂ) ⊗ₜ[ℚ] x)
  rw [TensorProduct.tmul_neg]
  simpa only [M, LinearMap.baseChange_tmul] using h

/-- The rotation of the compact Gaussian elliptic curve induces the
actual rational quadratic action and its inverse complex character. -/
theorem exists_compactEllipticRationalRotation_with_chart :
    ∃ (t : X ≅ X) (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀),
      let f : V.toOver ⟶ V.toOver := Over.homMk t.hom ht
      let T := (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 f).hom
      compactAuxiliaryGenericPoint .E₀ ≫ t.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryWeierstrassDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E₀ ∧
      (ellipticChartInclusion false).left ≫ t.hom =
        Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫ (ellipticChartInclusion false).left ∧
      T * T = -1 ∧ ∃ u : Complexification H, u ≠ 0 ∧ T.baseChange ℂ u = -Complex.I • u ∧
        bettiComplexificationEquiv V 1 u ∈ V.pureBettiSubspace 1 0 := by
  obtain ⟨t,ht,a,hξ,hj,_,hβ,_,hβDeck,hβHodge⟩ := exists_compactEllipticHolomorphicBettiClass_deck_with_chart
  let f : V.toOver ⟶ V.toOver := Over.homMk t.hom ht
  let β := Algebraic.Map.algebraicDeRhamBettiMap V.toOver 1 a
  let down := Smooth.ReferenceCongruence.bettiDownEquiv V.toOver 1
  let e := bettiComplexificationEquiv V 1
  let u := e.symm (down β)
  let T := (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 f).hom
  have hu₀ : u ≠ 0 := by
    intro hz
    apply hβ
    apply down.injective
    apply e.symm.injective
    change u = e.symm (down 0)
    rw [map_zero down,map_zero e.symm]
    exact hz
  have hu : T.baseChange ℂ u = -Complex.I • u := by
    apply e.injective
    rw [map_smul, show e u = down β from e.apply_symm_apply _]
    have hn := complexification_pullback (V := V) (W := V) f 1 u
    change e (T.baseChange ℂ u) = schemeBettiMap (ModuleCat.of ℂ ℂ) 1 f (e u) at hn
    rw [hn,show e u = down β from e.apply_symm_apply _]
    have hd := congrArg down hβDeck
    change schemeBettiMap (ModuleCat.of ℂ ℂ) 1 f (down β) = down (-Complex.I • β) at hd
    rwa [map_smul] at hd
  refine ⟨t,ht,hξ,hj,rationalSquareOfRotation compactEllipticRationalBetti_finrank T u hu₀ hu,u,hu₀,hu,?_⟩
  rw [show e u = down β from e.apply_symm_apply _]
  exact hβHodge

theorem exists_compactEllipticRationalRotation :
    ∃ (t : X ≅ X) (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀),
      let f : V.toOver ⟶ V.toOver := Over.homMk t.hom ht
      let T := (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 f).hom
      T * T = -1 ∧ ∃ u : Complexification H, u ≠ 0 ∧ T.baseChange ℂ u = -Complex.I • u ∧
        bettiComplexificationEquiv V 1 u ∈ V.pureBettiSubspace 1 0 := by
  obtain ⟨t,ht,_,_,hT,u,hu₀,hu,huH⟩ := exists_compactEllipticRationalRotation_with_chart
  exact ⟨t,ht,hT,u,hu₀,hu,huH⟩

#print axioms exists_compactEllipticRationalRotation_with_chart
#print axioms exists_compactEllipticRationalRotation

end
end MumfordUpstream.GaussianAuxiliaryCurves
