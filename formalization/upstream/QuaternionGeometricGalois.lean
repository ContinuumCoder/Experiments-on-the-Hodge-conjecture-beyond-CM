import MumfordUpstream.QuaternionActualExteriorSummand
import OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent

/-! Absolute coefficient conjugation permutes the actual sixfold embedding
projectors, since the composing algebraic endomorphisms are rational. -/

namespace Mumford.QuaternionHodgeStructure

open Module TensorProduct
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped TensorProduct

noncomputable section

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E]

private theorem scalarConjugate_baseChange_end {U : Type*} [AddCommGroup U] [Module ℚ U]
    (σ : ℂ ≃ₐ[ℚ] ℂ) (T : Module.End ℚ U) (v : Complexification U) :
    scalarConjugate ℚ ℂ U σ (T.baseChange ℂ v) = T.baseChange ℂ (scalarConjugate ℚ ℂ U σ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a v => rfl
  | add v w hv hw => simp only [map_add, hv, hw]

/-- The individual trace-dual embedding projector on actual abelian H¹
is sent to the projector of the conjugate embedding. -/
theorem scalarConjugate_sixfold_embedding_projector
    (H : WeightOneHodgeStructure (E × E)) (B : CMKnownResults.CM.HodgeRealization H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ E)
    (τ : Emb E) (σ : ℂ ≃ₐ[ℚ] ℂ) (v : Complexification (B.abelianVariety.variety.rationalCohomology 1)) :
    let U := B.abelianVariety.variety.rationalCohomology 1
    scalarConjugate ℚ ℂ U σ (∑ i, τ (b i) • (sixfoldBettiAction E H B (b.traceDual i)).baseChange ℂ v) =
      ∑ i, (σ.toAlgHom.comp τ) (b i) •
        (sixfoldBettiAction E H B (b.traceDual i)).baseChange ℂ (scalarConjugate ℚ ℂ U σ v) := by
  dsimp only
  simp only [map_sum, scalarConjugate_smul, scalarConjugate_baseChange_end, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]

#print axioms scalarConjugate_sixfold_embedding_projector

end

end Mumford.QuaternionHodgeStructure
