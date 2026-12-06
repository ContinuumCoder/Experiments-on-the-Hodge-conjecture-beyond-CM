import MumfordUpstream.AnalyticChartHolomorphicForms
import MumfordUpstream.NormalChartLogGermPoincare
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.HolomorphicPullback

/-! The normal-chart primitive is a primitive in the actual holomorphic
de Rham complex of a punctured coordinate neighborhood. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter ContinuousAlternatingMap TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℂ] ℂ

theorem analyticChartHolomorphicForm_d (U : Opens E) (q : ℕ) (a : E → Form E q)
    (ha : AnalyticOnNhd ℂ a U) :
    Holomorphic.DeRhamComplex.differential E U q (analyticChartHolomorphicForm U q a ha) =
      analyticChartHolomorphicForm U (q+1) (extDeriv a) (fun _ hx => analyticAt_extDeriv (ha _ hx)) := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective (q+1)
  rw [Holomorphic.DeRhamComplex.inclusion_differential,analyticChartHolomorphicForm_inclusion,
    analyticChartHolomorphicForm_inclusion,OpenEquivalence.smoothOpenManifoldEquiv_d,
    analyticChartSmoothForm_d]

theorem analyticChartHolomorphicForm_congr (U : Opens E) (q : ℕ) {a b : E → Form E q}
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U) (h : Set.EqOn a b U) :
    analyticChartHolomorphicForm U q a ha = analyticChartHolomorphicForm U q b hb := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective q
  rw [analyticChartHolomorphicForm_inclusion,analyticChartHolomorphicForm_inclusion]
  congr 1
  apply OpenD.SmoothOpenForm.ext
  intro x
  change (a x).restrictScalars ℝ = (b x).restrictScalars ℝ
  rw [h x.property]

theorem analyticChartHolomorphicForm_add (U : Opens E) (q : ℕ) {a b : E → Form E q}
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U) :
    analyticChartHolomorphicForm U q (a+b) (fun x hx => (ha x hx).add (hb x hx)) =
      analyticChartHolomorphicForm U q a ha + analyticChartHolomorphicForm U q b hb := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective q
  rw [map_add,analyticChartHolomorphicForm_inclusion,analyticChartHolomorphicForm_inclusion,
    analyticChartHolomorphicForm_inclusion,← map_add]
  congr 1

/-- Delete the normal zero section from an actual open neighborhood. -/
def normalChartPuncturedOpen (U : Opens (E × ℂ)) : Opens (E × ℂ) :=
  ⟨{z | z ∈ U ∧ z.2 ≠ 0}, U.isOpen.inter (isOpen_ne_fun continuous_snd continuous_const)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

/-- A closed logarithmic form of degree ≥2 becomes an exact native
holomorphic form on a punctured neighborhood, with a logarithmic primitive. -/
theorem exists_holomorphicLogNormalChartPrimitive (n : ℕ) (x : E)
    (a : E × ℂ → Form E (n+2)) (b : E × ℂ → Form E (n+1))
    (ha : AnalyticAt ℂ a (x,0)) (hb : AnalyticAt ℂ b (x,0))
    (hc : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), tangentialExtDeriv a z = 0 ∧
      z.2 • fderiv ℂ a z (0,1) = tangentialExtDeriv b z) :
    ∃ A : E × ℂ → Form E (n+1), ∃ B : E × ℂ → Form E n,
    ∃ V : Opens (E × ℂ), (x,(0 : ℂ)) ∈ V ∧
    ∃ hP : AnalyticOnNhd ℂ (logarithmicFormOfCoefficients A B) (normalChartPuncturedOpen V),
    ∃ hL : AnalyticOnNhd ℂ (logarithmicFormOfCoefficients a b) (normalChartPuncturedOpen V),
      Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) (n+1)
        (analyticChartHolomorphicForm (normalChartPuncturedOpen V) (n+1)
          (logarithmicFormOfCoefficients A B) hP) =
      analyticChartHolomorphicForm (normalChartPuncturedOpen V) (n+2)
        (logarithmicFormOfCoefficients a b) hL := by
  obtain ⟨A,B,hA,hB,hD⟩ := exists_logarithmicFormLocalPrimitive n x a b ha hb hc
  have hExt := ha.eventually_analyticAt.and (hb.eventually_analyticAt.and
    (hA.eventually_analyticAt.and (hB.eventually_analyticAt.and hD)))
  obtain ⟨V,hV,hVopen,hx⟩ := eventually_nhds_iff.mp hExt
  let U : Opens (E × ℂ) := ⟨V,hVopen⟩
  have hP : AnalyticOnNhd ℂ (logarithmicFormOfCoefficients A B) (normalChartPuncturedOpen U) :=
    fun z hz => logarithmicFormOfCoefficients_analyticAt hz.2 (hV z hz.1).2.2.1 (hV z hz.1).2.2.2.1
  have hL : AnalyticOnNhd ℂ (logarithmicFormOfCoefficients a b) (normalChartPuncturedOpen U) :=
    fun z hz => logarithmicFormOfCoefficients_analyticAt hz.2 (hV z hz.1).1 (hV z hz.1).2.1
  refine ⟨A,B,U,hx,hP,hL,?_⟩
  rw [analyticChartHolomorphicForm_d]
  apply analyticChartHolomorphicForm_congr
  exact fun z hz => (hV z hz.1).2.2.2.2 hz.2

/-- In degree one the actual native holomorphic germ of a closed log form
differs from its constant residue times the meridian by an exact form. -/
theorem exists_holomorphicLogNormalChartMeridianRepresentative (x : E)
    (a : E × ℂ → Form E 1) (b : E × ℂ → Form E 0)
    (ha : AnalyticAt ℂ a (x,0)) (hb : AnalyticAt ℂ b (x,0))
    (hc : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), tangentialExtDeriv a z = 0 ∧
      z.2 • fderiv ℂ a z (0,1) = tangentialExtDeriv b z) :
    ∃ P : E × ℂ → Form (E × ℂ) 0,
    ∃ V : Opens (E × ℂ), (x,(0 : ℂ)) ∈ V ∧
    ∃ hP : AnalyticOnNhd ℂ P V,
    ∃ hL : AnalyticOnNhd ℂ (logarithmicFormOfCoefficients a b) (normalChartPuncturedOpen V),
    ∃ hM : AnalyticOnNhd ℂ (logarithmicFormOfCoefficients
      (0 : E × ℂ → Form E 1) (fun _ => b (x,0))) (normalChartPuncturedOpen V),
      analyticChartHolomorphicForm (normalChartPuncturedOpen V) 1 (logarithmicFormOfCoefficients a b) hL =
        Holomorphic.DeRhamComplex.differential (E × ℂ) (normalChartPuncturedOpen V) 0
          (analyticChartHolomorphicForm (normalChartPuncturedOpen V) 0 P (fun z hz => hP z hz.1)) +
        analyticChartHolomorphicForm (normalChartPuncturedOpen V) 1
          (logarithmicFormOfCoefficients (0 : E × ℂ → Form E 1) (fun _ => b (x,0))) hM := by
  obtain ⟨p,hp,hD⟩ := logarithmicFormGerm_degreeOne_model x a b ha hb hc
  let P (z : E × ℂ) := ambientHorizontalExtension (p z)
  let L := logarithmicFormOfCoefficients a b
  let M := logarithmicFormOfCoefficients (0 : E × ℂ → Form E 1) (fun _ => b (x,0))
  have hP : AnalyticAt ℂ P (x,0) := ambientHorizontalExtension_analyticAt hp
  have hExt := ha.eventually_analyticAt.and (hb.eventually_analyticAt.and (hP.eventually_analyticAt.and hD))
  obtain ⟨V,hV,hVopen,hx⟩ := eventually_nhds_iff.mp hExt
  let U : Opens (E × ℂ) := ⟨V,hVopen⟩
  have hPU : AnalyticOnNhd ℂ P U := fun z hz => (hV z hz).2.2.1
  have hL : AnalyticOnNhd ℂ L (normalChartPuncturedOpen U) :=
    fun z hz => logarithmicFormOfCoefficients_analyticAt hz.2 (hV z hz.1).1 (hV z hz.1).2.1
  have hM : AnalyticOnNhd ℂ M (normalChartPuncturedOpen U) :=
    fun z hz => logarithmicFormOfCoefficients_analyticAt hz.2 analyticAt_const analyticAt_const
  refine ⟨P,U,hx,hPU,hL,hM,?_⟩
  rw [analyticChartHolomorphicForm_d, ← analyticChartHolomorphicForm_add]
  apply analyticChartHolomorphicForm_congr
  exact fun z hz => (hV z hz.1).2.2.2 hz.2

#print axioms analyticChartHolomorphicForm_d
#print axioms analyticChartHolomorphicForm_add
#print axioms exists_holomorphicLogNormalChartPrimitive
#print axioms exists_holomorphicLogNormalChartMeridianRepresentative

end
end MumfordUpstream.LogarithmicMeridian
