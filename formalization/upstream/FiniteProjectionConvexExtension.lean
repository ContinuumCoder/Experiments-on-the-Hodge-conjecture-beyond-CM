import MumfordUpstream.CyclicPeriodIntervalEndpoint
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Convex.Topology

/-! A lift over a convex domain extends to its closure through a
compact finite projection. This applies to the two-parameter
homotopies used to displace a lifted interval. -/

namespace MumfordUpstream

open Set Filter Metric Topology
open Mumford.CyclicPeriodField

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The connected local pieces pick a unique limiting point in each
finite fibre. The resulting extension is continuous on the closure
and still has the prescribed projection. -/
theorem exists_finiteProjection_convexExtension
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y Z : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z]
    (π : Y → Z) (hπ : Continuous π) (hFin : ∀ z : Z, (π ⁻¹' {z}).Finite)
    (A : Set X) (hA : Convex ℝ A)
    (f : X → Y) (hf : ContinuousOn f A) (g : X → Z) (hg : ContinuousOn g (closure A))
    (hProj : ∀ x ∈ A, π (f x) = g x) :
    ∃ F : C(closure A, Y),
      (∀ x : A, F ⟨x.val,subset_closure x.property⟩ = f x.val) ∧
      ∀ x : closure A, π (F x) = g x.val := by
  have hLim (x : X) (hx : x ∈ closure A) :
      ∃ y : Y, π y = g x ∧ Tendsto f (𝓝[A] x) (𝓝 y) := by
    have : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hBasis : (𝓝[A] x).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => ball x ε ∩ A) :=
      Metric.nhdsWithin_basis_ball
    have hT : Tendsto (π ∘ f) (𝓝[A] x) (𝓝 (g x)) := by
      apply ((hg x hx).mono_left (nhdsWithin_mono _ subset_closure)).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hProj s hs).symm
    exact (existsUnique_limit_of_connected_basis_of_finite_fiber hBasis hπ hT (hFin (g x))
      (fun ε _ => ((convex_ball x ε).inter hA).isPreconnected.image f
        (hf.mono inter_subset_right))).exists
  let G := extendFrom A f
  have hG : ContinuousOn G (closure A) :=
    continuousOn_extendFrom Subset.rfl (fun x hx => ⟨(hLim x hx).choose,(hLim x hx).choose_spec.2⟩)
  refine ⟨⟨(closure A).domRestrict G,continuousOn_iff_continuous_domRestrict.mp hG⟩,?_,?_⟩
  · intro x
    exact extendFrom_eq (subset_closure x.property) (hf x.val x.property)
  · intro x
    obtain ⟨y,hy,hyLim⟩ := hLim x.val x.property
    change π (G x.val) = _
    rw [show G x.val = y from extendFrom_eq x.property hyLim]
    exact hy

#print axioms exists_finiteProjection_convexExtension

end

end MumfordUpstream
