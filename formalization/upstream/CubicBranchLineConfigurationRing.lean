import MumfordUpstream.CubicBranchCertifiedZariski
import MumfordUpstream.CubicWitnessBranchLines
import MumfordUpstream.PolynomialOpenRefinement

/-! The affine plane coordinates along the branch line are regular on a common principal open. -/

namespace MumfordUpstream.CubicAmbientTopology

open Polynomial Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private abbrev line (q : CubicBranchParameter) (t : ℂ) := branchLineFromWitness q t

private abbrev DistinctBranch := {t : CubicBranchParameter // Function.Injective t.points}

private theorem linePlaneCoordinate_isPolynomialQuotient (i : PlaneParameter) :
    IsPolynomialQuotient (Subtype.val : DistinctBranch → CubicBranchParameter)
      (fun t => i.elim (fun j => t.val.rows.entries j.1 j.2) (fun _ => t.val.gamma)) := by
  have hp (i : CubicBranchParameterIndex) :
      IsPolynomialQuotient (Subtype.val : DistinctBranch → CubicBranchParameter) (fun t => t.val i) := by
    simpa only [MvPolynomial.eval_X] using IsPolynomialQuotient.polynomial (a := Subtype.val) (MvPolynomial.X i)
  cases i with
  | inr _ => exact hp (.inr ())
  | inl i =>
    simp only [Sum.elim_inl,CubicBranchParameter.rows,branchPlaneRows_eq_withInverses,branchRowsWithInverses]
    apply IsPolynomialQuotient.finsetProd
    intro k hk
    refine ((hp (.inl (.inl i.2))).sub (hp (.inl (.inl k))) |>.inv ?_).mul
      ((hp (.inl (.inr i.1))).sub (hp (.inl (.inl k))))
    intro t
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hk) (Sum.inl_injective (t.property h)).symm)

def branchLineConfigurationEvaluation (q : CubicBranchParameter) (t : ℂ) : ConfigurationRing →+* ℂ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℂ) (fun i : PlaneParameter =>
    i.elim (fun j => (line q t).rows.entries j.1 j.2) (fun _ => (line q t).gamma))

theorem exists_branchLineConfigurationRing (q : CubicBranchParameter) (d : ℂ[X])
    (h : ∀ t, d.eval t ≠ 0 → Function.Injective (line q t).points) :
    ∃ e : ℂ[X], (∀ t, e.eval t ≠ 0 ↔ d.eval t ≠ 0) ∧
      ∃ f : ConfigurationRing →+* Localization.Away e,
        ∀ t (ht : e.eval t ≠ 0), (polynomialOpenEval e t ht).comp f = branchLineConfigurationEvaluation q t := by
  classical
  choose P Q hPQ using linePlaneCoordinate_isPolynomialQuotient
  obtain ⟨e,hE,x,hX⟩ := exists_polynomialOpen_fractions d
    (fun i => branchLinePolynomial q (P i)) (fun i => branchLinePolynomial q (Q i))
  have hDom (t : ℂ) : e.eval t ≠ 0 ↔ d.eval t ≠ 0 := by
    refine ⟨fun ht => ((hE t).mp ht).1,fun ht => (hE t).mpr ⟨ht,?_⟩⟩
    intro i
    rw [eval_branchLinePolynomial]
    exact (hPQ i ⟨line q t,h t ht⟩).1
  let c := (algebraMap ℂ (Localization.Away e)).comp (Rat.castHom ℂ)
  let f := MvPolynomial.eval₂Hom c x
  refine ⟨e,hDom,f,?_⟩
  intro t ht
  apply MvPolynomial.ringHom_ext
  · intro a
    change polynomialOpenEval e t ht (f (MvPolynomial.C a)) = branchLineConfigurationEvaluation q t (MvPolynomial.C a)
    simp only [f,branchLineConfigurationEvaluation,MvPolynomial.eval₂Hom_C]
    change polynomialOpenEval e t ht (algebraMap ℂ[X] (Localization.Away e) (Polynomial.C (a : ℂ))) = _
    rw [polynomialOpenEval_algebraMap,Polynomial.eval_C]
    rfl
  · intro i
    change polynomialOpenEval e t ht (f (MvPolynomial.X i)) = branchLineConfigurationEvaluation q t (MvPolynomial.X i)
    simp only [f,branchLineConfigurationEvaluation,MvPolynomial.eval₂Hom_X',hX,
      eval_branchLinePolynomial,eval_branchLinePolynomial]
    exact (hPQ i ⟨line q t,h t ((hDom t).mp ht)⟩).2.symm

#print axioms exists_branchLineConfigurationRing

end
end MumfordUpstream.CubicAmbientTopology
