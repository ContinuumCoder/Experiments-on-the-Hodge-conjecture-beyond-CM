import MumfordUpstream.PrimitiveWedgeNorm
import MumfordUpstream.TopCovectorBasisEvaluation
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct

/-! The normalized primitive norm as a nonnegative multiple of the Kähler top form. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.CovectorProduct.CM.Construction
open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3900
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def pairedRealBasis {n : ℕ} (b : Module.Basis (Fin n) ℂ E) :
    Module.Basis (Fin (n+n)) ℝ E :=
  (Complex.basisOneI.smulTower b).reindex (pairedIndex n)

theorem pairedRealBasis_eq_pairedVectors {n : ℕ} (b : Module.Basis (Fin n) ℂ E) :
    (pairedRealBasis b : Fin (n+n) → E) = pairedVectors b := by
  funext j
  obtain ⟨⟨i,k⟩, rfl⟩ := (pairedIndex n).surjective j
  rw [pairedRealBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.smulTower_apply]
  fin_cases i
  · change Complex.basisOneI 0 • b k = pairedVectors b (pairedIndex n (0,k))
    rw [pairedVectors_even]
    simp [Complex.basisOneI]
  · change Complex.basisOneI 1 • b k = pairedVectors b (pairedIndex n (1,k))
    rw [pairedVectors_odd]
    simp [Complex.basisOneI]

/-- A signed coefficient identity fixes the common complex phase.
Removing that phase makes the actual middle wedge a nonnegative
multiple of the actual coframe Kähler top power. -/
theorem primitiveMiddleWedge_nonnegative_Kahler_multiple (n : ℕ)
    (b : Module.Basis (Fin n) ℂ E) (a ac : FormValue E n) (ζ : ℂ) (hζ : ζ ≠ 0)
    (h : ∀ σ : Equiv.Perm (Fin (n+n)),
      σ.sign • ac (fun i => pairedRealBasis b (σ (Fin.natAdd n i))) =
        ζ * star (a (fun i => pairedRealBasis b (σ (Fin.castAdd n i))))) :
    ∃ c : ℝ, 0 ≤ c ∧
      ζ⁻¹ • covectorWedge a ac = c • covectorTwoProduct n (fun _ => coframeKahlerForm b) ∧
      (c = 0 → a = 0) := by
  let B := pairedRealBasis b
  let ω := covectorTwoProduct n (fun _ => coframeKahlerForm b)
  let r := (((n.factorial : ℝ) * (n.factorial : ℝ))⁻¹)
  let s := ∑ σ : Equiv.Perm (Fin (n+n)), Complex.normSq (a (fun i => B (σ (Fin.castAdd n i))))
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hw : covectorWedge a ac B = r • (ζ * (s : ℂ)) :=
    covectorWedge_eq_normSq_sum_of_signed_blocks n a ac B ζ h
  obtain ⟨d, hd, hω⟩ := coframeKahlerForm_top_positive_multiple b
  have hωB : ω B = d • (2 : ℂ)^n := by
    rw [show ω = _ from hω, ContinuousAlternatingMap.smul_apply,
      show (B : Fin (n+n) → E) = _ from pairedRealBasis_eq_pairedVectors b,
      holomorphicRankOneProduct_dual_eval _ b (basisHolomorphicCovector_basis b)]
  let k : ℝ := d * 2^n
  have hk : 0 < k := mul_pos hd (pow_pos (by norm_num) n)
  have hωk : ω B = (k : ℂ) := by
    simpa only [k, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] using hωB
  let c : ℝ := r*s/k
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by positivity) hs) hk.le
  refine ⟨c, hc, ?_, ?_⟩
  · apply topCovector_eq_of_basis_eval_eq B
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, hw, hωk]
    change ζ⁻¹ * (r • (ζ * (s : ℂ))) = c • (k : ℂ)
    simp only [Complex.real_smul, smul_eq_mul]
    have hc' : c*k = r*s := div_mul_cancel₀ _ hk.ne'
    rw [← Complex.ofReal_mul, hc', Complex.ofReal_mul]
    field_simp [hζ] <;> ring
  · intro hz
    apply covector_eq_zero_of_wedge_zero_of_signed_blocks n a ac B ζ hζ h
    have hp : r*s = 0 := (div_eq_zero_iff.mp hz).resolve_right hk.ne'
    rw [hw]
    change (r : ℂ) * (ζ * (s : ℂ)) = 0
    rw [mul_left_comm (r : ℂ) ζ, ← Complex.ofReal_mul, hp,
      Complex.ofReal_zero, mul_zero]

#print axioms primitiveMiddleWedge_nonnegative_Kahler_multiple

end
end Mumford.Betti
