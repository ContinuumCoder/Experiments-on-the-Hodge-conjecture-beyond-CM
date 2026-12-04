import MumfordUpstream.RelativeAnalyticChart
import Mumford.CubicLocalNormalForm

/-! A transverse analytic level equation gives a regular relative
chart over a complex parameter. -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem exists_relativeRegularLevelChart {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ℂ × (ι → ℂ) → ℂ) (s : ℂ) (x : ι → ℂ) (i : ι)
    (ha : AnalyticAt ℂ F (s,x)) {L : (ι → ℂ) →L[ℂ] ℂ}
    (hd : HasStrictFDerivAt (fun y => F (s,y)) L x) (hi : L (Pi.single i 1) ≠ 0) :
    ∃ U : OpenPartialHomeomorph (ℂ × (ι → ℂ)) (ℂ × (ι → ℂ)),
      (s,x) ∈ U.source ∧
      (∀ w, (U w).1 = w.1 ∧ (U w).2 i = F w) ∧
        AnalyticAt ℂ (U.symm : ℂ × (ι → ℂ) → ℂ × (ι → ℂ)) (U (s,x)) := by
  let f (w : ℂ × (ι → ℂ)) := replaceCoordinate i (fun y => F (w.1,y)) w.2
  have hf : AnalyticAt ℂ f (s,x) := by
    apply AnalyticAt.pi
    intro j
    by_cases hij : j = i
    · subst j
      have h : (fun w : ℂ × (ι → ℂ) => f w i) = F := by
        funext w
        rcases w with ⟨a,b⟩
        simp [f,replaceCoordinate]
      rw [h]
      exact ha
    · have hj : AnalyticAt ℂ (fun w : ℂ × (ι → ℂ) => w.2 j) (s,x) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt x).comp
          (analyticAt_snd (p := (s,x)))
      simpa [f,replaceCoordinate,hij] using hj
  obtain ⟨C,hC⟩ := replaceCoordinate_hasStrictFDerivAt x i hd hi
  obtain ⟨U,hU,hE,hI⟩ := exists_relativeAnalyticChart_of_fibre_equiv f s x hf C hC.hasFDerivAt
  refine ⟨U,hU,fun w => ?_,?_⟩
  · rw [show U w = (w.1,f w) from congrFun hE w]
    simp [f,replaceCoordinate]
  · rw [show U (s,x) = (s,f (s,x)) from congrFun hE (s,x)]
    exact hI

#print axioms exists_relativeRegularLevelChart

end
end MumfordUpstream.CubicAmbientTopology
