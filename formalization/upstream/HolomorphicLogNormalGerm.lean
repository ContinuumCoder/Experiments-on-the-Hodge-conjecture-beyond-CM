import MumfordUpstream.HolomorphicNormalVectorPrimitive
import Mathlib.Order.Filter.Germ.Basic

/-! The normal logarithmic differential on the actual complex analytic
coefficient germs in a product chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open Filter Set TopologicalSpace
open scoped Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private abbrev NormalGerm (x : E) (F : Type) := Germ (𝓝 (x,(0 : ℂ))) F

/-- Restriction of the representative function to the zero section. -/
def restrictNormalGerm (x : E) (a : NormalGerm x F) : Germ (𝓝 x) F :=
  a.compTendsto (fun y : E => (y,0)) (continuous_id.prodMk continuous_const).continuousAt

/-- Pullback of a tangential germ by the product projection. -/
def extendNormalGerm (x : E) (a : Germ (𝓝 x) F) : NormalGerm x F :=
  a.compTendsto Prod.fst (continuous_fst.continuousAt (x := (x,(0 : ℂ))))

theorem restrictNormalGerm_extendNormalGerm (x : E) (a : Germ (𝓝 x) F) :
    restrictNormalGerm x (extendNormalGerm x a) = a := by
  induction a using Germ.inductionOn with
  | h a => rfl

/-- The Euler operator in the normal variable. Differentiation respects
equality in a neighborhood, so this is defined on the actual germs. -/
def logNormalDerivativeGerm (x : E) (a : NormalGerm x F) : NormalGerm x F :=
  Quotient.map (fun f z => z.2 • fderiv ℂ f z (0,1)) (by
    intro f g he
    have hfg : f =ᶠ[𝓝 (x,(0 : ℂ))] g := he
    exact (hfg.fderiv (𝕜 := ℂ)).mono (fun z hz => congrArg (fun L => z.2 • L (0,1)) hz)) a

theorem restrictNormalGerm_logNormalDerivativeGerm (x : E) (a : NormalGerm x F) :
    restrictNormalGerm x (logNormalDerivativeGerm x a) = 0 := by
  induction a using Germ.inductionOn with
  | h a =>
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun y => zero_smul ℂ (fderiv ℂ a (y,0) (0,1)))

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

private theorem normal_in_ball (x : E) {r : ℝ} (z : E × ℂ)
    (hz : z ∈ Metric.ball (x,(0 : ℂ)) r) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (z.1,t • z.2) ∈ Metric.ball (x,(0 : ℂ)) r := by
  rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] at hz ⊢
  exact ⟨hz.1, (by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz.2)⟩

/-- Euler-closed holomorphic germs are pulled back from the zero section. -/
theorem extend_restrictNormalGerm_of_logNormalDerivativeGerm_zero (x : E)
    (f : E × ℂ → F) (hf : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), DifferentiableAt ℂ f z)
    (h : logNormalDerivativeGerm x (f : NormalGerm x F) = 0) :
    extendNormalGerm x (restrictNormalGerm x (f : NormalGerm x F)) = f := by
  have h₀ : ∀ᶠ z in 𝓝 (x,(0 : ℂ)), z.2 • fderiv ℂ f z (0,1) = 0 :=
    Germ.coe_eq.mp h
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp (inter_mem hf h₀)
  let U : Opens (E × ℂ) := ⟨Metric.ball (x,(0 : ℂ)) r,Metric.isOpen_ball⟩
  have hU : ∀ z ∈ (U : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ U :=
    normal_in_ball x
  change ((fun z : E × ℂ => f (z.1,0)) : NormalGerm x F) = f
  apply Germ.coe_eq.mpr
  filter_upwards [Metric.ball_mem_nhds (x,(0 : ℂ)) hr] with z hz
  exact (eq_zeroSection_of_logNormalDerivative_zero U hU f
    (fun y hy => (hrs hy).1.differentiableWithinAt) (fun y hy => (hrs hy).2) z hz).symm

variable [FiniteDimensional ℂ F] [CompleteSpace F]

/-- A germ with zero residue is an actual normal logarithmic derivative,
with a holomorphic primitive vanishing along the zero section. -/
theorem exists_logNormalDerivativeGerm_of_restrictNormalGerm_zero (x : E)
    (f : E × ℂ → F) (hf : AnalyticAt ℂ f (x,0))
    (h : restrictNormalGerm x (f : NormalGerm x F) = 0) :
    ∃ p : E × ℂ → F, (∀ᶠ z in 𝓝 (x,(0 : ℂ)), DifferentiableAt ℂ p z) ∧
      (∀ y : E, p (y,0) = 0) ∧
      logNormalDerivativeGerm x (p : NormalGerm x F) = f := by
  obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let U : Opens (E × ℂ) := ⟨Metric.ball (x,(0 : ℂ)) r,Metric.isOpen_ball⟩
  obtain ⟨p,hp₀,hp,he⟩ := exists_holomorphicLogNormalVectorPrimitive U
    (normal_in_ball x) f (fun _ h => hrs h)
  have h₀ : ∀ᶠ y in 𝓝 x, f (y,0) = 0 := Germ.coe_eq.mp h
  have h₀' : ∀ᶠ z : E × ℂ in 𝓝 (x,(0 : ℂ)), f (z.1,0) = 0 :=
    (continuous_fst.continuousAt (x := (x,(0 : ℂ)))).eventually h₀
  refine ⟨p,?_,hp₀,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (x,(0 : ℂ)) hr] with z hz
    exact hp.differentiableAt (U.isOpen.mem_nhds hz)
  ·
    apply Germ.coe_eq.mpr
    filter_upwards [Metric.ball_mem_nhds (x,(0 : ℂ)) hr,h₀'] with z hz hz₀
    simpa only [hz₀,sub_zero] using (he z hz).symm

#print axioms restrictNormalGerm_logNormalDerivativeGerm
#print axioms extend_restrictNormalGerm_of_logNormalDerivativeGerm_zero
#print axioms exists_logNormalDerivativeGerm_of_restrictNormalGerm_zero

end
end MumfordUpstream.LogarithmicMeridian
