import Mumford.CyclicPeriodCoveringMap
import Mumford.CyclicPeriodPathIntegral

/-! Vanishing periods on finite chains of actual lifted paths make
integration path-independent on the unbranched Kummer curve. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A parametrized path in the actual cover, with continuously
differentiable base coordinate on the integration interval. -/
structure CoverIntervalPath (b : CoverType) (p : IncidenceIndex → ℂ) where
  start : unbranchedCover b p
  finish : unbranchedCover b p
  base : ℝ → ℂ
  lift : ℝ → ℂ
  start_eq : (base 0,lift 0) = start.val
  finish_eq : (base 1,lift 1) = finish.val
  continuous_base : ContinuousOn base (uIcc (0:ℝ) 1)
  continuous_lift : ContinuousOn lift (uIcc (0:ℝ) 1)
  differentiable_base : DifferentiableOn ℝ base (uIcc (0:ℝ) 1)
  continuous_velocity : ContinuousOn (deriv base) (uIcc (0:ℝ) 1)
  avoids_branches : ∀ t ∈ uIcc (0:ℝ) 1, base t ∉ Set.range p
  covering_eq : ∀ t ∈ uIcc (0:ℝ) 1, (lift t)^b.coverDegree = (coverBranchPolynomial b p).eval (base t)

def CoverIntervalPath.integral {b : CoverType} {p : IncidenceIndex → ℂ}
    (P : CoverIntervalPath b p) (q : ℂ → ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, deriv P.base t * (q (P.base t) / P.lift t)

/-- Concatenation and reversal of genuine covering-curve intervals,
keeping the integral along the chain. -/
inductive CoverPeriodChain {b : CoverType} {p : IncidenceIndex → ℂ} (q : ℂ → ℂ) :
    unbranchedCover b p → unbranchedCover b p → ℂ → Prop
  | refl (x) : CoverPeriodChain q x x 0
  | path (P : CoverIntervalPath b p) : CoverPeriodChain q P.start P.finish (P.integral q)
  | trans {x y z a b} : CoverPeriodChain q x y a → CoverPeriodChain q y z b → CoverPeriodChain q x z (a+b)
  | reverse {x y a} : CoverPeriodChain q x y a → CoverPeriodChain q y x (-a)

private def periodChainSetoid {b : CoverType} {p : IncidenceIndex → ℂ} (q : ℂ → ℂ) :
    Setoid (unbranchedCover b p) where
  r x y := ∃ c : ℂ, CoverPeriodChain q x y c
  iseqv := ⟨fun x => ⟨0,CoverPeriodChain.refl x⟩,
    (fun ⟨a,ha⟩ => ⟨-a,ha.reverse⟩), (fun ⟨a,ha⟩ ⟨d,hd⟩ => ⟨a+d,ha.trans hd⟩)⟩

private theorem periodChain_value_unique {b : CoverType} {p : IncidenceIndex → ℂ} (q : ℂ → ℂ)
    (hZero : ∀ x : unbranchedCover b p, ∀ c : ℂ, CoverPeriodChain q x x c → c = 0)
    {x y : unbranchedCover b p} {a d : ℂ} (hA : CoverPeriodChain q x y a)
    (hD : CoverPeriodChain q x y d) : a = d := by
  have h := hZero y (-(a:ℂ)+d) (hA.reverse.trans hD)
  linear_combination -h

/-- Vanishing of the periods of closed chains yields an integral
potential on the actual unbranched cover. It may be independently
normalized on each component. -/
theorem exists_unbranched_potential_of_closed_periods_zero (b : CoverType) (p : IncidenceIndex → ℂ)
    (q : ℂ → ℂ)
    (hZero : ∀ x : unbranchedCover b p, ∀ c : ℂ, CoverPeriodChain q x x c → c = 0) :
    ∃ U : unbranchedCover b p → ℂ, ∀ P : CoverIntervalPath b p,
      U P.finish - U P.start = P.integral q := by
  let S := periodChainSetoid (b := b) (p := p) q
  let ref (x : unbranchedCover b p) := (Quotient.mk S x).out
  have hRef (x : unbranchedCover b p) : ∃ c : ℂ, CoverPeriodChain q (ref x) x c :=
    Quotient.exact (Quotient.out_eq (Quotient.mk S x))
  let U (x : unbranchedCover b p) := Classical.choose (hRef x)
  have hU (x : unbranchedCover b p) : CoverPeriodChain q (ref x) x (U x) :=
    Classical.choose_spec (hRef x)
  refine ⟨U,fun P => ?_⟩
  have hP := CoverPeriodChain.path (q := q) P
  have hrefs : ref P.start = ref P.finish := by
    change (Quotient.mk S P.start).out = (Quotient.mk S P.finish).out
    exact congrArg Quotient.out (Quotient.sound (s := S) ⟨P.integral q,hP⟩)
  have H := (hU P.start).trans hP
  rw [hrefs] at H
  have he := periodChain_value_unique q hZero (hU P.finish) H
  rw [he,add_sub_cancel_left]

#print axioms exists_unbranched_potential_of_closed_periods_zero

end

end Mumford.CyclicPeriodField
