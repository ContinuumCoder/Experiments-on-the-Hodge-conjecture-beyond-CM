import MumfordUpstream.HolomorphicNormalPrimitive
import Mathlib.Analysis.Calculus.MeanValue

/-! The coefficient complex for the logarithmic derivative in one normal
variable. This computes its kernel and cokernel by literal restriction to
the zero section, also for the coefficient spaces of tangential forms. -/

namespace MumfordUpstream.LogarithmicMeridian

open Set TopologicalSpace
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]

/-- The kernel of the Euler derivative consists of functions pulled
back from the zero section. The segment is traversed towards zero so
the derivative bound is needed only where the normal coordinate is
nonzero. -/
theorem eq_zeroSection_of_logNormalDerivative_zero (U : Opens (E × ℂ))
    (hU : ∀ z ∈ (U : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U)
    (f : E × ℂ → F) (hf : DifferentiableOn ℂ f U)
    (h : ∀ z ∈ U, z.2 • fderiv ℂ f z (0,1) = 0) :
    ∀ z ∈ U, f z = f (z.1,0) := by
  intro z hz
  by_cases hz₀ : z.2 = 0
  · exact congrArg f (Prod.ext rfl hz₀)
  let L (t : ℝ) : E × ℂ := (z.1,(1 - t) • z.2)
  have hL (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ U :=
    hU z hz (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hc : ContinuousOn (f ∘ L) (Icc (0:ℝ) 1) :=
    hf.continuousOn.comp (by fun_prop) hL
  have hd (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivWithinAt (f ∘ L) 0 (Ici t) t := by
    have htU := hL t (Ico_subset_Icc_self ht)
    have hn : (L t).2 ≠ 0 := smul_ne_zero (sub_ne_zero.mpr (ne_of_gt ht.2)) hz₀
    have hDz : fderiv ℂ f (L t) (0,1) = 0 :=
      (smul_eq_zero.mp (h _ htU)).resolve_left hn
    have hD : HasDerivAt L (0,-z.2) t := by
      have h₁ := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
      simpa only [L,Pi.sub_apply,id,zero_sub,neg_smul,one_smul] using
        (hasDerivAt_const t z.1).prodMk (h₁.smul_const z.2)
    have hF := (hf.differentiableAt (U.isOpen.mem_nhds htU)).hasFDerivAt
    have H := (hF.restrictScalars ℝ).comp_hasDerivAt t hD
    change HasDerivAt (f ∘ L) (fderiv ℂ f (L t) (0,-z.2)) t at H
    have he : ((0:E),-z.2) = (-z.2) • ((0,1) : E × ℂ) := by simp
    rw [he,map_smul,hDz,smul_zero] at H
    exact H.hasDerivWithinAt
  have hEq := constant_of_has_deriv_right_zero hc hd (1:ℝ) ⟨zero_le_one,le_rfl⟩
  simpa only [Function.comp_apply,L,sub_self,zero_smul,sub_zero,one_smul] using hEq.symm

variable [FiniteDimensional ℂ F]

/-- Taking a holomorphic logarithmic primitive in the normal direction
works simultaneously for the finite coefficient vector of a form. -/
theorem exists_holomorphicLogNormalVectorPrimitive (U : Opens (E × ℂ))
    (hU : ∀ z ∈ (U : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U)
    (f : E × ℂ → F) (hf : AnalyticOnNhd ℂ f U) :
    ∃ P : E × ℂ → F, (∀ z : E, P (z,0) = 0) ∧ DifferentiableOn ℂ P U ∧
      ∀ z ∈ U, f z - f (z.1,0) = z.2 • fderiv ℂ P z (0,1) := by
  let b := Module.finBasis ℂ F
  let c (i : Fin (Module.finrank ℂ F)) : F →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
  have hc (i : Fin (Module.finrank ℂ F)) : AnalyticOnNhd ℂ (fun z => c i (f z)) U :=
    fun z hz => ((c i).analyticAt (f z)).comp (hf z hz)
  choose g h₀ hd he using fun i =>
    exists_holomorphicLogNormalPrimitive U hU (fun z => c i (f z)) (hc i)
  let P (z : E × ℂ) := ∑ i, g i z • b i
  have hDer (z : E × ℂ) (hz : z ∈ U) (s : Finset (Fin (Module.finrank ℂ F))) :
      HasFDerivAt (fun y : E × ℂ => ∑ i ∈ s, g i y • b i)
        (∑ i ∈ s, (fderiv ℂ (g i) z).smulRight (b i)) z := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (hasFDerivAt_const (𝕜 := ℂ) (0 : F) z)
    | insert i s his ih =>
      have h := ((hd i).differentiableAt (U.isOpen.mem_nhds hz)).hasFDerivAt.smul_const (b i)
      have heq : (fun y : E × ℂ => ∑ j ∈ insert i s, g j y • b j) =
          (fun y => g i y • b i) + (fun y => ∑ j ∈ s, g j y • b j) := by
        funext y
        exact Finset.sum_insert his
      rw [heq,Finset.sum_insert his]
      exact h.add ih
  refine ⟨P,fun z => by simp [P,h₀],fun z hz => ?_,?_⟩
  · exact (hDer z hz Finset.univ).differentiableAt.differentiableWithinAt
  · intro z hz
    have hRep (v : F) : ∑ i, c i v • b i = v := b.sum_repr v
    rw [(hDer z hz Finset.univ).fderiv]
    calc
      f z - f (z.1,0) = ∑ i, (c i (f z) - c i (f (z.1,0))) • b i := by
        simpa only [map_sub] using (hRep (f z - f (z.1,0))).symm
      _ = _ := by
        simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [he i z hz,mul_smul]

#print axioms eq_zeroSection_of_logNormalDerivative_zero
#print axioms exists_holomorphicLogNormalVectorPrimitive

end
end MumfordUpstream.LogarithmicMeridian
