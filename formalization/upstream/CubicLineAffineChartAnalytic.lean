import MumfordUpstream.CubicBranchAnalyticCorrections
import MumfordUpstream.CubicNativeMovingGerm

/-! The two moving translated linear frames are jointly holomorphic
along every certified witness line. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial Matrix
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.PolynomialQuotientsOn
open MumfordUpstream.CubicAnalyticJets

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Each function in the polynomial quotient ring extends
holomorphically near every point of the line domain. -/
theorem branchLine_quotient_has_analytic_extension {S : Set ℂ} (q : CubicBranchParameter)
    (f : polynomialQuotientRing (fun s : S => branchLineFromWitness q s.val)) :
    ∃ f' : ℂ → ℂ, (∀ s : S, f' s.val = f.val s) ∧ ∀ s : S, AnalyticAt ℂ f' s.val := by
  obtain ⟨p,d,h⟩ := branchLine_polynomialQuotient q f
  refine ⟨fun t => p.eval t / d.eval t, fun s => (h s).2.symm, fun s => ?_⟩
  exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p) s.val (mem_univ s.val)).div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) d) s.val (mem_univ s.val)) (h s).1

/-- The moving frame, including the actual translation to the marked
section, varies holomorphically in the parameter and the coordinates. -/
theorem branchLine_affineFrame_has_analytic_extension {S : Set ℂ} (q : CubicBranchParameter)
    (hGood : ∀ s ∈ S, Function.Injective (branchLineFromWitness q s).points ∧
      (branchLineFromWitness q s).toPlaneParameter ∈ certifiedCubicPlaneParameters) (j : Fin 2) :
    ∃ Φ : ℂ × Coordinates 5 → Coordinates 5,
      (∀ (s : S) (x : Coordinates 5), AnalyticAt ℂ Φ (s.val,x)) ∧
      ∀ s : S,
        let t := branchLineFromWitness q s.val
        ∃ (h₀ : t.rows.entries 0 2 ≠ 0) (h₁ : t.rows.entries 1 2 ≠ 0)
          (hA : (coefficients t.rows t.gamma).a5Base ≠ 0)
          (hdet : sectionChartEvaluation t.rows t.gamma h₀ h₁ hA sectionFrameDeterminant ≠ 0),
          ∀ x, Φ (s.val,x) = actualFramedCenter t.rows t.gamma j +
            movingFrameEquiv t.rows t.gamma h₀ h₁ hA hdet j x := by
  let a (s : S) := branchLineFromWitness q s.val
  have hCert (s : S) : (a s).toPlaneParameter ∈ certifiedCubicPlaneParameters :=
    (hGood s.val s.property).2
  choose h₀ h₁ hA hdet _hOpen using hCert
  let φ (c : FrameChart) : polynomialQuotientRing a :=
    ⟨fun s => framedConfigurationPoint (a s).rows (a s).gamma (h₀ s) (h₁ s) (hA s) (hdet s) c,
      framedConfigurationPoint_isPolynomialQuotient a (fun s => (hGood s.val s.property).1)
        h₀ h₁ hA hdet c⟩
  choose P hP hPAnalytic using fun i : Fin 5 => branchLine_quotient_has_analytic_extension q (φ (framedCentre j i))
  choose L hL hLAnalytic using fun i k : Fin 4 =>
    branchLine_quotient_has_analytic_extension q (φ (chartFrameInverse j i k))
  let Φ (w : ℂ × Coordinates 5) : Coordinates 5 :=
    fun i => P i w.1 + Fin.lastCases (w.2 (Fin.last 4))
      (fun k : Fin 4 => ∑ l : Fin 4, L k l w.1 * w.2 l.castSucc) i
  refine ⟨Φ,fun s x => ?_,fun s => ?_⟩
  · apply AnalyticAt.pi
    intro i
    have ht (k : Fin 5) : AnalyticAt ℂ (fun w : ℂ × Coordinates 5 => w.2 k) (s.val,x) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt x).comp
        (analyticAt_snd (p := (s.val,x)))
    have hp (k : Fin 5) : AnalyticAt ℂ (fun w : ℂ × Coordinates 5 => P k w.1) (s.val,x) :=
      AnalyticAt.comp (g := P k) (f := Prod.fst) (hPAnalytic k s) analyticAt_fst
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [Φ, Fin.lastCases_last, Pi.add_def] using (hp (Fin.last 4)).add (ht (Fin.last 4))
    · have hTerm (l : Fin 4) : AnalyticAt ℂ (fun w : ℂ × Coordinates 5 =>
          L k l w.1 * w.2 l.castSucc) (s.val,x) :=
        (AnalyticAt.comp (g := L k l) (f := Prod.fst) (hLAnalytic k l s) analyticAt_fst).mul (ht l.castSucc)
      have hSum (T : Finset (Fin 4)) : AnalyticAt ℂ
          (fun w : ℂ × Coordinates 5 => ∑ l ∈ T, L k l w.1 * w.2 l.castSucc) (s.val,x) := by
        classical
        induction T using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using (analyticAt_const (v := (0 : ℂ)))
        | insert l T hl hT =>
          simpa only [Finset.sum_insert hl, Pi.add_def] using (hTerm l).add hT
      simpa only [Φ, Fin.lastCases_castSucc, Pi.add_def] using (hp k.castSucc).add (hSum Finset.univ)
  · dsimp only
    refine ⟨h₀ s, h₁ s, hA s, hdet s, fun x => ?_⟩
    funext i
    have he (k : Fin 5) : P k s.val = actualFramedCenter (a s).rows (a s).gamma j k :=
      (hP k s).trans (congrFun (framedCentre_atPoint _ _ _ _ _ _ j) k)
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [show Φ (s.val,x) (Fin.last 4) = P (Fin.last 4) s.val + x (Fin.last 4) by
        simp only [Φ,Fin.lastCases_last]]
      rw [he, Pi.add_apply, movingFrameEquiv_last]
    · rw [show Φ (s.val,x) k.castSucc = P k.castSucc s.val + ∑ l, L k l s.val * x l.castSucc by
        simp only [Φ,Fin.lastCases_castSucc]]
      rw [he, Pi.add_apply, movingFrameEquiv_castSucc]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [hL k l s]

#print axioms branchLine_affineFrame_has_analytic_extension

end
end MumfordUpstream.CubicAmbientTopology

