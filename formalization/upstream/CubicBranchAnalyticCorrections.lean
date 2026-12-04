import MumfordUpstream.CubicBranchLineDenominators
import MumfordUpstream.CubicNewtonAnalyticGerm

/-! The actual quartic substitution is analytic jointly in the line
parameter and the ambient coordinates. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial
open Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open MumfordUpstream.CubicAnalyticJets

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem analyticAt_eval_parameterPolynomial {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι (Polynomial ℂ)) (x : ℂ × (ι → ℂ)) :
    AnalyticAt ℂ (fun y : ℂ × (ι → ℂ) =>
      eval y.2 (P.map (Polynomial.evalRingHom y.1))) x := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    simp only [map_C, eval_C]
    exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p) x.1 (mem_univ x.1)).comp
      (analyticAt_fst (p := x))
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, map_X, eval_X]
    have hi : AnalyticAt ℂ (fun y : ℂ × (ι → ℂ) => y.2 i) x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt x.2).comp
        (analyticAt_snd (p := x))
    exact hP.mul hi

/-- Extending the rational coefficients off the certified set gives a
jointly holomorphic correction near every tested parameter. -/
theorem branchLine_correctionFive_has_analytic_extension
    {S : Set ℂ} (q : CubicBranchParameter)
    (D : Fin 4 → BranchPolynomial (polynomialQuotientRing (fun s : S => branchLineFromWitness q s.val))) :
    ∃ D' : ℂ → Fin 4 → BranchPolynomial ℂ,
      (∀ s : S, ∀ i, D' s.val i =
        (D i).map (quotientEvaluation (fun u : S => branchLineFromWitness q u.val) s)) ∧
      ∀ (s : S) (x : Coordinates 5),
        AnalyticAt ℂ (fun y : ℂ × Coordinates 5 => correctionFive (D' y.1) y.2) (s.val,x) := by
  choose P r h using fun i => branchLine_clearDenominators q (D i)
  let D' (t : ℂ) (i : Fin 4) :=
    C ((r i).eval t)⁻¹ * (P i).map (Polynomial.evalRingHom t)
  refine ⟨D', fun s i => ?_, fun s x => ?_⟩
  · dsimp only [D']
    rw [(h i s).2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (h i s).1, map_one, one_mul]
  · apply AnalyticAt.pi
    intro i
    have ha (k : Fin 5) : AnalyticAt ℂ (fun y : ℂ × Coordinates 5 => y.2 k) (s.val,x) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt x).comp
        (analyticAt_snd (p := (s.val,x)))
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [correctionFive_last] using ha (Fin.last 4)
    · let L := (ContinuousLinearMap.fst ℂ ℂ (Coordinates 5)).prod
        ((ContinuousLinearMap.pi (fun i : Fin 4 =>
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i.castSucc)).comp
          (ContinuousLinearMap.snd ℂ ℂ (Coordinates 5)))
      have hcoord : AnalyticAt ℂ
          (fun y : ℂ × Coordinates 5 => (y.1, fun k : Fin 4 => y.2 k.castSucc)) (s.val,x) :=
        L.analyticAt (s.val,x)
      have hP : AnalyticAt ℂ (fun y : ℂ × Coordinates 5 =>
          eval (fun k : Fin 4 => y.2 k.castSucc) ((P j).map (Polynomial.evalRingHom y.1))) (s.val,x) :=
        AnalyticAt.comp (g := fun y : ℂ × Coordinates 4 =>
          eval y.2 ((P j).map (Polynomial.evalRingHom y.1)))
          (f := fun y : ℂ × Coordinates 5 => (y.1, fun k : Fin 4 => y.2 k.castSucc))
          (analyticAt_eval_parameterPolynomial (P j) (s.val, fun k : Fin 4 => x k.castSucc)) hcoord
      have hr : AnalyticAt ℂ (fun y : ℂ × Coordinates 5 => (r j).eval y.1) (s.val,x) :=
        AnalyticAt.comp (g := fun v : ℂ => (r j).eval v) (f := Prod.fst)
          ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (r j)) s.val (mem_univ s.val))
          (analyticAt_fst (p := (s.val,x)))
      have h := (ha j.castSucc).add ((hr.inv (h j s).1).mul hP)
      simp only [correctionFive_castSucc]
      change AnalyticAt ℂ (fun y : ℂ × Coordinates 5 =>
        y.2 j.castSucc + eval (fun k : Fin 4 => y.2 k.castSucc) (D' y.1 j)) (s.val,x)
      convert h using 1
      funext y
      simp only [D', map_mul, eval_C, Pi.add_apply, Pi.mul_apply, Pi.inv_apply]

#print axioms branchLine_correctionFive_has_analytic_extension

end
end MumfordUpstream.CubicAmbientTopology

