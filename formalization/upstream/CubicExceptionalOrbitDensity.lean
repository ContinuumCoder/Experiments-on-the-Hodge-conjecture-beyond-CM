import MumfordUpstream.CubicAnalyticNormalPivot
import Mumford.CubicToricTransverse

/-! Density of the one-boundary-coordinate orbit in the actual strict
exceptional chart. Nonvanishing in a coordinate tangent to the orbit
lets the other boundary coordinates move away from zero. -/

namespace MumfordUpstream.CubicExceptionalOrbitDensity

open MvPolynomial Filter Set TopologicalSpace
open Mumford.Cubic Mumford.Cubic.Toric MumfordUpstream.CubicCompactPivotChart
open scoped Topology Polynomial

noncomputable section

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

/-- At a transverse point, the zero set with only the specified boundary
coordinate vanishing is dense in the corresponding coordinate slice. -/
theorem mem_closure_singleBoundary_orbit {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℂ) (x : ι → ℂ) (i j : ι) (hF : eval x P = 0)
    (hj : x j = 0) (hi : x i ≠ 0) (h : eval x (pderiv i P) ≠ 0) :
    x ∈ closure {y : ι → ℂ | eval y P = 0 ∧ y j = 0 ∧ ∀ k ≠ j, y k ≠ 0} := by
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  obtain ⟨e,hx,hxt,he,hA,hRes⟩ := exists_analytic_normalPivotChart P i x h
  let b (t : ℂ) (k : ι) := if k = i ∨ k = j then 0 else if x k = 0 then t else x k
  have hb₀ : b 0 = normalPivot P i x := by
    funext k
    by_cases hk : k = i
    · simp [b,normalPivot,hk,hF]
    · by_cases hj' : k = j
      · subst k
        simp [b,normalPivot,hji,hj]
      · by_cases hn : x k = 0 <;> simp [b,normalPivot,hk,hj',hn]
  have hb : Continuous b := continuous_pi fun k => by
    by_cases hK : k = i ∨ k = j
    · simpa only [b, ite_eq_left hK] using (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
    · by_cases hK' : x k = 0
      · simp only [b, ite_eq_right hK, ite_eq_left hK']
        change Continuous (id : ℂ → ℂ)
        exact continuous_id
      · simpa only [b, ite_eq_right hK, ite_eq_right hK'] using
          (continuous_const : Continuous fun _ : ℂ => x k)
  let bN := 𝓝[≠] (0 : ℂ)
  have hblim : Tendsto b bN (𝓝 (normalPivot P i x)) :=
    hb₀ ▸ hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he₀ : e.symm (normalPivot P i x) = x := by rw [← he]; exact e.left_inv hx
  have hzlim : Tendsto (fun t => e.symm (b t)) bN (𝓝 x) :=
    he₀ ▸ hA.continuousAt.tendsto.comp hblim
  have htgt : ∀ᶠ t in bN, b t ∈ e.target := hblim.eventually (e.open_target.mem_nhds hxt)
  have hpivot : ∀ᶠ t in bN, e.symm (b t) i ≠ 0 :=
    ((continuous_apply i).continuousAt.tendsto.comp hzlim).eventually
      (isOpen_compl_singleton.mem_nhds hi)
  let : NeBot bN := inferInstanceAs (NeBot (𝓝[≠] (0 : ℂ)))
  apply mem_closure_of_tendsto hzlim
  filter_upwards [htgt, hpivot, show ∀ᶠ t in bN, t ≠ 0 from self_mem_nhdsWithin] with t ht hPivot hn
  have hother (k : ι) (hk : k ≠ i) : e.symm (b t) k = b t k := by
    have h' := congrFun (e.right_inv ht) k
    simpa only [he, normalPivot, Function.update_of_ne hk] using h'
  refine ⟨(hRes _ ht).trans (by simp [b]), (hother j hji).trans (by simp [b]), ?_⟩
  intro k hk
  by_cases hi' : k = i
  · simpa only [hi'] using hPivot
  · rw [hother k hi']
    by_cases hz : x k = 0 <;> simp [b,hi',hk,hz,hn]

/-- The local result applies on every actual Newton chart at both
centres, using the certified transversality inside its coordinate stratum. -/
theorem strictOrbit_dense_at_exceptional_coordinate (κ δ : ℂ) (f : Mumford.Cubic.NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial Mumford.Cubic.NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ j, d j) (a : Fin 29) (j : Fin 5) (x : Fin 5 → ℂ)
    (hOrigin : monomialMap a x = 0)
    (hP : eval x (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)) = 0)
    (hj : x j = 0) :
    x ∈ closure {y : Fin 5 → ℂ | eval y (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)) = 0 ∧
      y j = 0 ∧ ∀ k ≠ j, y k ≠ 0} := by
  obtain ⟨i,hi,h⟩ := strictPolynomial_transverse_over_origin κ δ f hκ ht G hG a x hOrigin hP
  exact mem_closure_singleBoundary_orbit _ x i j hP hj hi h

#print axioms strictOrbit_dense_at_exceptional_coordinate

end
end MumfordUpstream.CubicExceptionalOrbitDensity
