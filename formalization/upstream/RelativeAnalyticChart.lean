import MumfordUpstream.RelativeAnalyticCorrectionChart

/-! The relative inverse-function theorem when the fiber derivative
is an arbitrary continuous linear equivalence. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Set Topology
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def relativeTriangularLinearEquiv (B : ℂ →L[ℂ] E) (L : E ≃L[ℂ] E) :
    (ℂ × E) ≃L[ℂ] (ℂ × E) := by
  let first := ContinuousLinearMap.fst ℂ ℂ E
  let second := ContinuousLinearMap.snd ℂ ℂ E
  let T := first.prod (B.comp first + L.toContinuousLinearMap.comp second)
  let Ti := first.prod (L.symm.toContinuousLinearMap.comp (second - B.comp first))
  refine { __ := T.toLinearMap
           invFun := Ti
           left_inv := ?_
           right_inv := ?_
           continuous_toFun := T.continuous
           continuous_invFun := Ti.continuous }
  · intro z
    change (z.1,L.symm (B z.1 + L z.2 - B z.1)) = z
    rw [add_sub_cancel_left,L.symm_apply_apply]
  · intro z
    change (z.1,B z.1 + L (L.symm (z.2 - B z.1))) = z
    rw [L.apply_symm_apply,sub_eq_add_neg,add_left_comm,add_neg_cancel,add_zero]

omit [CompleteSpace E] in
private theorem relativeTriangularLinearEquiv_apply (B : ℂ →L[ℂ] E) (L : E ≃L[ℂ] E) (z : ℂ × E) :
    relativeTriangularLinearEquiv B L z = (z.1,B z.1 + L z.2) := rfl

/-- A jointly holomorphic map with invertible fiber derivative defines
a relative analytic coordinate chart. -/
theorem exists_relativeAnalyticChart_of_fibre_equiv
    (f : ℂ × E → E) (s : ℂ) (x : E) (ha : AnalyticAt ℂ f (s,x))
    (L : E ≃L[ℂ] E) (hFibre : HasFDerivAt (fun y : E => f (s,y)) L.toContinuousLinearMap x) :
    ∃ U : OpenPartialHomeomorph (ℂ × E) (ℂ × E), (s,x) ∈ U.source ∧
      (U : ℂ × E → ℂ × E) = (fun w => (w.1,f w)) ∧
        AnalyticAt ℂ (U.symm : ℂ × E → ℂ × E) (s,f (s,x)) := by
  let d := fderiv ℂ f (s,x)
  let I := ContinuousLinearMap.inl ℂ ℂ E
  let J := ContinuousLinearMap.inr ℂ ℂ E
  let B := d.comp I
  have hJArg : HasFDerivAt (fun y : E => (s,y)) J x := by
    have he : J = (0 : E →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ E) := by
      apply ContinuousLinearMap.ext
      intro y
      rfl
    rw [he]
    exact (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have hJ : d.comp J = L.toContinuousLinearMap :=
    (ha.differentiableAt.hasFDerivAt.comp x hJArg).fderiv.symm.trans hFibre.fderiv
  let G : ℂ × E → ℂ × E := fun z => (z.1,f z)
  have hG : AnalyticAt ℂ G (s,x) := (analyticAt_fst (p := (s,x))).prod ha
  let C := relativeTriangularLinearEquiv B L
  have hd : C.toContinuousLinearMap = (ContinuousLinearMap.fst ℂ ℂ E).prod d := by
    apply ContinuousLinearMap.ext
    intro z
    change C z = (z.1,d z)
    rw [relativeTriangularLinearEquiv_apply]
    congr 1
    have hJz : d (J z.2) = L z.2 :=
      DFunLike.congr_fun hJ z.2
    rw [← hJz]
    change d (I z.1) + d (J z.2) = d z
    rw [← map_add]
    congr 1
    rcases z with ⟨a,b⟩
    simp [I,J]
  have hDeriv : HasFDerivAt G C.toContinuousLinearMap (s,x) := by
    rw [hd]
    exact (ContinuousLinearMap.fst ℂ ℂ E).hasFDerivAt.prodMk ha.differentiableAt.hasFDerivAt
  let hω : ContDiffAt ℂ ω G (s,x) := hG.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let U := hω.toOpenPartialHomeomorph G hDeriv hn
  refine ⟨U,hω.mem_toOpenPartialHomeomorph_source hDeriv hn,rfl,?_⟩
  change AnalyticAt ℂ (hω.localInverse hDeriv hn) (G (s,x))
  exact (hω.to_localInverse hDeriv hn).analyticAt

#print axioms exists_relativeAnalyticChart_of_fibre_equiv

end
end MumfordUpstream.CubicAmbientTopology

