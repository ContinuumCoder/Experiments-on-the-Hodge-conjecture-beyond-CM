import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace

/-! # Neighborhoods in ambient and normal charts -/

namespace Mumford.ThomOpenBases

open Set TopologicalSpace Metric

noncomputable section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-- Every open neighborhood in a normed-space manifold admits a smaller
contractible open neighborhood. -/
theorem charted_contractibleOpenBasis [ChartedSpace E X] (x : X) (V : Opens X) (hx : x ∈ V) :
    ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V := by
  let c := chartAt E x
  have hxc : x ∈ c.source := mem_chart_source E x
  let K : Set X := (V : Set X) ∩ c.source
  have hK : IsOpen K := V.isOpen.inter c.open_source
  have hKc : K ⊆ c.source := inter_subset_right
  have hcK : IsOpen (c '' K) := c.isOpen_image_of_subset_source hK hKc
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hcK (c x) ⟨x, ⟨hx, hxc⟩, rfl⟩
  let B := Metric.ball (c x) ε
  have hB : B ⊆ c.symm.source := fun u hu => by
    obtain ⟨z, hz, rfl⟩ := hsub hu
    exact c.map_source (hKc hz)
  let W : Opens X := ⟨c.symm '' B, c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hB⟩
  refine ⟨W, ⟨c x, Metric.mem_ball_self hε, c.left_inv hxc⟩, ?_, ?_⟩
  · exact (c.symm.homeomorphOfImageSubsetSource hB rfl).contractibleSpace_iff.mp (Metric.contractibleSpace_ball hε)
  · rintro y ⟨u, hu, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub hu
    rw [c.left_inv (hKc hz)]
    exact hz.1

/-- A punctured positive-radius ball in a real normed vector space of
dimension greater than one is path connected. -/
theorem puncturedBall_isPathConnected (hE : 1 < Module.rank ℝ E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : E) r \ {0}) := by
  let e := OpenPartialHomeomorph.univBall (0 : E) r
  have hsource : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have htarget : e.target = ball (0 : E) r := OpenPartialHomeomorph.univBall_target _ hr
  have he0 : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have himage : e '' ({0}ᶜ : Set E) = ball (0 : E) r \ {0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxs : x ∈ e.source := hsource.symm ▸ trivial
      refine ⟨htarget ▸ e.map_source hxs, ?_⟩
      intro hy
      apply hx
      have h0s : (0 : E) ∈ e.source := hsource.symm ▸ trivial
      exact e.injOn hxs h0s ((Set.mem_singleton_iff.mp hy).trans he0.symm)
    · rintro ⟨hy, hy0⟩
      have hyt : y ∈ e.target := htarget.symm ▸ hy
      refine ⟨e.symm y, ?_, e.right_inv hyt⟩
      intro hx
      apply hy0
      exact (e.right_inv hyt).symm.trans ((congrArg e (Set.mem_singleton_iff.mp hx)).trans he0)
  rw [← himage]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hE 0).image'
    (e.continuousOn.mono (fun x _ => hsource.symm ▸ trivial))

#print axioms charted_contractibleOpenBasis
#print axioms puncturedBall_isPathConnected

end

end Mumford.ThomOpenBases
