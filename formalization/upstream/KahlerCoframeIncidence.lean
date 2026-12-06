import MumfordUpstream.KahlerPairedSymbols
import MumfordUpstream.MiddleSlotSets
import MumfordUpstream.PrimitiveWedgeTopKahler
import MumfordUpstream.CurveLefschetzExteriorSymbols
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OrthonormalKahlerForm

/-! The primitive middle incidence equations for the actual Kähler form. -/

namespace Mumford.Betti

open MumfordUpstream.MiddleDegreeShuffle
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.OrthonormalKahlerForm.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions
open scoped InnerProductSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3800
set_option maxHeartbeats 2500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [IsScalarTower ℝ ℂ E]

private abbrev ξ {d : ℕ} (B : Module.Basis (Fin d) ℝ E) (i : Fin d) :=
  (B.coord i).toContinuousLinearMap

private theorem coframe_contraction_even {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (j : Fin n) :
    realTwoFormContraction (coframeKahlerForm b.toBasis) (pairedRealBasis b.toBasis (even n j)) =
      ξ (pairedRealBasis b.toBasis) (odd n j) := by
  let B := pairedRealBasis b.toBasis
  have hB : (B : Fin (n+n) → E) = pairedVectors b := pairedRealBasis_eq_pairedVectors b.toBasis
  have hI (i k : Fin n) : ⟪b i, b k⟫_ℂ = if i = k then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i k
  apply (show Function.Injective (fun f : E →L[ℝ] ℝ => f.toLinearMap) by
    intro f g h
    exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun h v))
  apply B.ext
  intro i
  have hc : ξ B (odd n j) (B i) = if i = odd n j then 1 else 0 := by
    change B.repr (B i) (odd n j) = _
    rw [B.repr_self, Finsupp.single_apply]
  change realTwoFormContraction (coframeKahlerForm b.toBasis) (B (even n j)) (B i) =
    ξ B (odd n j) (B i)
  rw [hc, realTwoFormContraction_eval, coframeKahlerForm_orthonormal_apply, Complex.ofReal_re]
  rw [show B (even n j) = b j by rw [hB, pairedVectors_even]]
  rcases slot_cases i with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [show B (even n i) = b i by rw [hB, pairedVectors_even], hI]
    have hn : even n i ≠ odd n j := fun h =>
      (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst ((pairedIndex n).injective h))
    rw [if_neg hn]
    split_ifs <;> simp
  · rw [show B (odd n i) = Complex.I • b i by rw [hB, pairedVectors_odd], inner_smul_right, hI]
    have hh : odd n i = odd n j ↔ i = j :=
      ⟨fun h => congrArg Prod.snd ((pairedIndex n).injective h), congrArg (odd n)⟩
    rw [if_congr hh rfl rfl]
    by_cases h : i = j
    · subst i
      simp
    · simp [h, Ne.symm h]

private theorem coframe_contraction_odd {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (j : Fin n) :
    realTwoFormContraction (coframeKahlerForm b.toBasis) (pairedRealBasis b.toBasis (odd n j)) =
      -ξ (pairedRealBasis b.toBasis) (even n j) := by
  let B := pairedRealBasis b.toBasis
  have hB : (B : Fin (n+n) → E) = pairedVectors b := pairedRealBasis_eq_pairedVectors b.toBasis
  have hI (i k : Fin n) : ⟪b i, b k⟫_ℂ = if i = k then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i k
  apply (show Function.Injective (fun f : E →L[ℝ] ℝ => f.toLinearMap) by
    intro f g h
    exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun h v))
  apply B.ext
  intro i
  have hc : ξ B (even n j) (B i) = if i = even n j then 1 else 0 := by
    change B.repr (B i) (even n j) = _
    rw [B.repr_self, Finsupp.single_apply]
  change realTwoFormContraction (coframeKahlerForm b.toBasis) (B (odd n j)) (B i) =
    -(ξ B (even n j) (B i))
  rw [hc, realTwoFormContraction_eval, coframeKahlerForm_orthonormal_apply, Complex.ofReal_re]
  rw [show B (odd n j) = Complex.I • b j by rw [hB, pairedVectors_odd]]
  rcases slot_cases i with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [show B (even n i) = b i by rw [hB, pairedVectors_even], inner_smul_left, hI]
    have hh : even n i = even n j ↔ i = j :=
      ⟨fun h => congrArg Prod.snd ((pairedIndex n).injective h), congrArg (even n)⟩
    rw [if_congr hh rfl rfl]
    by_cases h : i = j
    · subst i
      simp [Complex.star_def]
    · simp [h, Ne.symm h, Complex.star_def, Complex.conj_I]
  · rw [show B (odd n i) = Complex.I • b i by rw [hB, pairedVectors_odd],
      inner_smul_right, inner_smul_left, hI]
    have hn : odd n i ≠ even n j := fun h =>
      (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst ((pairedIndex n).injective h))
    rw [if_neg hn]
    by_cases h : j = i <;> simp [h, Complex.star_def, Complex.conj_I, Complex.I_mul_I]

/-- The coefficient of the actual Kähler wedge in a selected set of
basis slots is the sum over all its doubly occupied planes. -/
theorem coframeKahlerWedge_incidence {n m : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (a : FormValue E m) (hPrim : covectorWedge (coframeKahlerForm b.toBasis) a = 0)
    (u : Finset (Fin (n+n))) (hu : u.card = m+2) :
    ∑ i ∈ fullPlanes u, exteriorCoefficient (pairedRealBasis b.toBasis) a
      ((u.erase (even n i)).erase (odd n i)) = 0 := by
  let B := pairedRealBasis b.toBasis
  let κ := coframeKahlerForm b.toBasis
  let v := B ∘ u.orderEmbOfFin hu
  have hreal (w : Fin 2 → E) : (κ w).im = 0 := by
    have he : w = ![w 0,w 1] := by funext j; fin_cases j <;> rfl
    rw [he, coframeKahlerForm_orthonormal_apply, Complex.ofReal_im]
  have hW := wedge_realTwoForm_eq_doubleSymbol B κ m a hreal
  change covectorWedge κ a = 0 at hPrim
  rw [hPrim, show covectorDegreeCast (Nat.add_comm 2 m) (0 : FormValue E (2+m)) = 0 by ext w; simp [covectorDegreeCast_apply]] at hW
  let A (i : Fin (n+n)) :=
    exteriorDifferentialSymbol (m+1) (ξ B i) (exteriorDifferentialSymbol m
      (realTwoFormContraction κ (B i)) a) v
  have hS : ∑ i, A i = 0 := by
    have h := congrArg (ContinuousAlternatingMap.applyAddHom v) hW
    change (0 : ℂ) = ((1/2 : ℝ) • ∑ i, exteriorDifferentialSymbol (m+1) (ξ B i)
      (exteriorDifferentialSymbol m (realTwoFormContraction κ (B i)) a)) v at h
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
  let W (i : Fin n) := if even n i ∈ u ∧ odd n i ∈ u then
    exteriorCoefficient B a ((u.erase (even n i)).erase (odd n i)) else 0
  have hEven (i : Fin n) : A (even n i) = W i := by
    have h : (odd n i).val = (even n i).val+1 := by simp [even, odd, pairedIndex_val, Nat.add_comm]
    dsimp only [A, κ]
    rw [coframe_contraction_even b i]
    exact pairedWedge_even_odd_eval B u hu h a
  have hOdd (i : Fin n) : A (odd n i) = W i := by
    have h : (even n i).val+1 = (odd n i).val := by simp [even, odd, pairedIndex_val, Nat.add_comm]
    dsimp only [A, κ]
    rw [coframe_contraction_odd b i]
    change exteriorDifferentialSymbol (m+1) (ξ B (odd n i))
        ((exteriorSymbolBilinear m).flip a (-ξ B (even n i))) v = _
    rw [map_neg, map_neg, ContinuousAlternatingMap.neg_apply]
    change -(exteriorDifferentialSymbol (m+1) (ξ B (odd n i))
        (exteriorDifferentialSymbol m (ξ B (even n i)) a) v) = _
    rw [descendingPairedSymbol_eval_finset B u hu h a]
    by_cases hi : even n i ∈ u ∧ odd n i ∈ u
    · have he : (u.erase (odd n i)).erase (even n i) =
          (u.erase (even n i)).erase (odd n i) := by
        ext j
        simp only [Finset.mem_erase]
        tauto
      rw [if_pos ⟨hi.2,hi.1⟩, neg_neg, he]
      exact (if_pos hi).symm
    · rw [if_neg (fun hh => hi ⟨hh.2,hh.1⟩), neg_zero]
      exact (if_neg hi).symm
  have hpart : (∑ j, A j) = ∑ i : Fin n, (A (even n i) + A (odd n i)) := by
    rw [← (pairedIndex n).sum_comp A, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [Finset.sum_add_distrib]
  rw [hpart] at hS
  simp only [hEven, hOdd, ← two_mul] at hS
  rw [← Finset.mul_sum] at hS
  have hz := (mul_eq_zero.mp hS).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  simpa only [W, fullPlanes, Finset.sum_filter] using hz

#print axioms coframeKahlerWedge_incidence

end
end Mumford.Betti
