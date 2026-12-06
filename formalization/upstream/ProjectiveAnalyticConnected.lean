import OAI.Geometry.ComplexTorus.RiemannProjectivity.HolomorphicAlgebraizationGraph
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveVarietyRealization
import OAI.AlgebraicGeometry.Foundations.Scheme.ComplexPointExistence
import OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
import Mathlib.Topology.Connected.LocallyConnected

/-! # Analytic path connectivity of integral smooth projective varieties -/

namespace Mumford

open CategoryTheory AlgebraicGeometry Set Filter Topology
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.Geometry.ComplexTorus.RiemannProjectivity.HolomorphicAlgebraizationGraph.Constructions
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- If the analytic manifold were disconnected, a nonconstant locally
constant endomorphism with two values would algebraize. Irreducibility
and density of closed scheme points rule out its algebraic image. -/
theorem integralProjective_analyticPathConnected (V : IntegralProjectiveVariety) :
    PathConnectedSpace V.analyticSpace := by
  classical
  let : Nonempty V.analyticSpace := V.complexPoints_nonempty
  let : LocallyPathConnectedSpace V.analyticSpace :=
    OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace
      V.analyticModel V.analyticSpace
  have hp : PreconnectedSpace V.analyticSpace := by
    rw [preconnectedSpace_iff_connectedComponent]
    intro a
    by_contra h
    obtain ⟨b,hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp h
    let U := connectedComponent a
    have hU : IsClopen U := isClopen_connectedComponent
    have ha : a ∈ U := mem_connectedComponent
    let f (x : V.analyticSpace) := if x ∈ U then a else b
    have hloc (x : V.analyticSpace) : f =ᶠ[𝓝 x] (fun _ => f x) := by
      by_cases hx : x ∈ U
      · filter_upwards [hU.isOpen.mem_nhds hx] with y hy
        simp [f,hx,hy]
      · filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact (ite_eq_right hy).trans (ite_eq_right hx).symm
    let c : C(V.analyticSpace,V.analyticSpace) :=
      ⟨f,continuous_iff_continuousAt.mpr fun x => continuousAt_const.congr (hloc x).symm⟩
    have hhol : MDifferentiable 𝓘(ℂ,V.analyticModel) 𝓘(ℂ,V.analyticModel) c := by
      intro x
      exact mdifferentiableAt_const.congr_of_eventuallyEq (hloc x)
    let _ : IsIntegral V.toOver.left := V.property
    let _ : Smooth V.toOver.hom := V.presentation.smooth
    let _ : IsProper V.toOver.hom := V.presentation.projective.isProper
    obtain ⟨g,hg⟩ := HolomorphicAlgebraization.exists_algebraic_map
      V.presentation.projective V.presentation.projective c hhol
    let E := ComplexPointExistence.complexOverPointsEquivClosedPoints V.structureMap
    have hE (x : V.analyticSpace) : (E x).val = x.left (IsLocalRing.closedPoint ℂ) := rfl
    let a₀ : V.carrier := (E a).val
    let b₀ : V.carrier := (E b).val
    have hab : a₀ ≠ b₀ := fun he => hb (show b ∈ U from (E.injective (Subtype.ext he)) ▸ ha)
    have hgE (x : V.analyticSpace) : g.left (E x).val = (E (f x)).val := by
      rw [hE,hE]
      exact congrArg (fun v : V.analyticSpace => v.left (IsLocalRing.closedPoint ℂ))
        (hg x)
    have hga : g.left a₀ = a₀ := by simpa [f,ha,a₀] using hgE a
    have hgb : g.left b₀ = b₀ := by simpa [f,hb,U,b₀] using hgE b
    have hclosed : IsClosed ({a₀,b₀} : Set V.carrier) :=
      (E a).property.union (E b).property
    let : JacobsonSpace V.carrier := LocallyOfFiniteType.jacobsonSpace V.structureMap
    have hband : closedPoints V.carrier ⊆ g.left ⁻¹' ({a₀,b₀} : Set V.carrier) := by
      intro x hx
      let z : V.analyticSpace := E.symm ⟨x,hx⟩
      have hz : (E z).val = x := congrArg Subtype.val (E.apply_symm_apply ⟨x,hx⟩)
      change g.left x ∈ ({a₀,b₀} : Set V.carrier)
      rw [← hz,hgE]
      by_cases hzU : z ∈ U <;> simp [f,hzU,a₀,b₀]
    have hall : (Set.univ : Set V.carrier) ⊆ g.left ⁻¹' ({a₀,b₀} : Set V.carrier) := by
      rw [← closure_closedPoints]
      exact closure_minimal hband (hclosed.preimage g.left.continuous)
    let Ua : Set V.carrier := g.left ⁻¹' ({a₀} : Set V.carrier)ᶜ
    let Ub : Set V.carrier := g.left ⁻¹' ({b₀} : Set V.carrier)ᶜ
    have hUa : IsOpen Ua := (E a).property.isOpen_compl.preimage g.left.continuous
    have hUb : IsOpen Ub := (E b).property.isOpen_compl.preimage g.left.continuous
    have ha' : b₀ ∈ Ua := by
      change g.left b₀ ≠ a₀
      rw [hgb]
      exact hab.symm
    have hb' : a₀ ∈ Ub := by
      change g.left a₀ ≠ b₀
      rw [hga]
      exact hab
    have hi : IsPreirreducible (Set.univ : Set V.carrier) := PreirreducibleSpace.isPreirreducible_univ
    obtain ⟨x,_,hx₁,hx₂⟩ := hi Ua Ub hUa hUb ⟨b₀,Set.mem_univ _,ha'⟩ ⟨a₀,Set.mem_univ _,hb'⟩
    have hx := hall (Set.mem_univ x)
    change g.left x ∈ ({a₀,b₀} : Set V.carrier) at hx
    have h₁ : g.left x ≠ a₀ := hx₁
    have h₂ : g.left x ≠ b₀ := hx₂
    exact ((Set.mem_insert_iff.mp hx).elim h₁ (fun he => h₂ he))
  let : ConnectedSpace V.analyticSpace := { toPreconnectedSpace := hp, toNonempty := V.complexPoints_nonempty }
  exact PathConnectedSpace.of_locallyPathConnectedSpace

#print axioms integralProjective_analyticPathConnected

end

end Mumford
