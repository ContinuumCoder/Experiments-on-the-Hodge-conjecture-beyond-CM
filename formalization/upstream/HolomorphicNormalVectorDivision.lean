import MumfordUpstream.LogarithmicNormalDivision

/-! Analytic division by a normal coordinate applies to the entire
coefficient vector of a differential form. -/

namespace MumfordUpstream.LogarithmicMeridian

open Set TopologicalSpace
open scoped ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]

/-- A holomorphic coefficient vector minus its restriction to the zero
section is divisible by the actual normal coordinate, with a jointly
holomorphic coefficient vector. -/
theorem exists_holomorphic_normalVectorQuotient (U : Opens (E × ℂ))
    (hU : ∀ z ∈ (U : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U)
    (f : E × ℂ → F) (hf : AnalyticOnNhd ℂ f U) :
    ∃ g : E × ℂ → F, ContDiffOn ℝ ∞ g U ∧ DifferentiableOn ℂ g U ∧
      ∀ z ∈ U, f z - f (z.1,0) = z.2 • g z := by
  let b := Module.finBasis ℂ F
  let c (i : Fin (Module.finrank ℂ F)) : F →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
  have hc (i : Fin (Module.finrank ℂ F)) : AnalyticOnNhd ℂ (fun z => c i (f z)) U :=
    fun z hz => ((c i).analyticAt (f z)).comp (hf z hz)
  choose g hg hhol he using fun i => exists_holomorphic_normalQuotient U hU (fun z => c i (f z)) (hc i)
  let G (z : E × ℂ) := ∑ i, g i z • b i
  have hSmooth (s : Finset (Fin (Module.finrank ℂ F))) :
      ContDiffOn ℝ ∞ (fun z => ∑ i ∈ s, g i z • b i) U := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c := (0 : F)))
    | insert i s his ih =>
      have h : (fun z => ∑ j ∈ insert i s, g j z • b j) =
          (g i • (fun _ => b i)) + (fun z => ∑ j ∈ s, g j z • b j) := by
        funext z
        exact Finset.sum_insert his
      rw [h]
      exact ((hg i).smul contDiffOn_const).add ih
  have hDiff (s : Finset (Fin (Module.finrank ℂ F))) :
      DifferentiableOn ℂ (fun z => ∑ i ∈ s, g i z • b i) U := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (differentiableOn_const (c := (0 : F)))
    | insert i s his ih =>
      have h : (fun z => ∑ j ∈ insert i s, g j z • b j) =
          (fun z => g i z • b i) + (fun z => ∑ j ∈ s, g j z • b j) := by
        funext z
        exact Finset.sum_insert his
      rw [h]
      exact ((hhol i).smul_const (b i)).add ih
  refine ⟨G,?_,?_,?_⟩
  · exact hSmooth Finset.univ
  · exact hDiff Finset.univ
  · intro z hz
    have hRep (v : F) : ∑ i, c i v • b i = v := b.sum_repr v
    calc
      f z - f (z.1,0) = ∑ i, (c i (f z) - c i (f (z.1,0))) • b i := by
        simpa only [map_sub] using (hRep (f z - f (z.1,0))).symm
      _ = z.2 • G z := by
        simp only [G,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [he i z hz,mul_smul]

#print axioms exists_holomorphic_normalVectorQuotient

end
end MumfordUpstream.LogarithmicMeridian
