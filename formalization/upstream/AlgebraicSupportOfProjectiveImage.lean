import MumfordUpstream.GeometricConiveau
import MumfordUpstream.IntegralComplexAnalyticOpenPaths
import MumfordUpstream.BettiPushforward

/-! A morphism whose complex points lie in a prescribed algebraic
support has its scheme image in that support. An integral source
selects one component of the support. -/

namespace Mumford.Coniveau

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open Mumford.Betti (pointsMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

/-- Points of the finite union in the underlying scheme. -/
def Support.schemePoints {X : Variety} {r : ℕ} (D : Support X r) : Set X.carrier :=
  ⋃ i, range (D.component i).inclusion

theorem Support.isClosed_schemePoints {X : Variety} {r : ℕ} (D : Support X r) :
    IsClosed D.schemePoints := by
  apply isClosed_iUnion_of_finite
  intro i
  exact (D.component i).inclusion.isClosedEmbedding.isClosed_range

theorem Support.underlying_mem_schemePoints {X : Variety} {r : ℕ} (D : Support X r)
    (x : X.analyticSpace) (hx : x ∈ D.points) :
    schemeComplexPoints.underlying x ∈ D.schemePoints := by
  obtain ⟨i,y,hy⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨i,schemeComplexPoints.underlying y,?_⟩
  exact congrArg schemeComplexPoints.underlying hy

theorem Support.schemeImage_subset {R X : Variety} {r : ℕ} (D : Support X r)
    (f : R.toOver ⟶ X.toOver)
    (h : ∀ x : R.analyticSpace, pointsMap f x ∈ D.points) :
    range f.left ⊆ D.schemePoints := by
  let _ : IsProper R.toOver.hom := R.presentation.isProper
  let _ : LocallyOfFiniteType R.toOver.hom := inferInstance
  let : JacobsonSpace R.carrier := LocallyOfFiniteType.jacobsonSpace R.toOver.hom
  have hClosed : IsClosed (f.left ⁻¹' D.schemePoints) :=
    D.isClosed_schemePoints.preimage f.left.continuous
  have hPoints : closedPoints R.carrier ⊆ f.left ⁻¹' D.schemePoints := by
    intro x hx
    let y : schemeComplexPoints R.toOver :=
      Over.homMk (pointOfClosedPoint R.toOver.hom x hx) (pointOfClosedPoint_comp R.toOver.hom x hx)
    have hy : schemeComplexPoints.underlying y = x := pointOfClosedPoint_apply R.toOver.hom x hx _
    have hz := D.underlying_mem_schemePoints (pointsMap f y) (h y)
    change f.left (schemeComplexPoints.underlying y) ∈ D.schemePoints at hz
    rw [hy] at hz
    exact hz
  have hAll := closure_minimal hPoints hClosed
  rw [closure_closedPoints] at hAll
  exact fun y ⟨x,hx⟩ => hx ▸ hAll (mem_univ x)

theorem Support.schemeImage_subset_component {R X : Variety} {r : ℕ} (D : Support X r)
    (f : R.toOver ⟶ X.toOver)
    (h : ∀ x : R.analyticSpace, pointsMap f x ∈ D.points) :
    ∃ i, range f.left ⊆ range (D.component i).inclusion := by
  let _ : IsIntegral R.carrier := R.property
  have hη : f.left (genericPoint R.carrier) ∈ D.schemePoints :=
    D.schemeImage_subset f h (mem_range_self _)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hη
  have hClosed : IsClosed (f.left ⁻¹' range (D.component i).inclusion) :=
    (D.component i).inclusion.isClosedEmbedding.isClosed_range.preimage f.left.continuous
  have hGen : genericPoint R.carrier ∈ f.left ⁻¹' range (D.component i).inclusion := hi
  have hAll := closure_minimal (singleton_subset_iff.mpr hGen) hClosed
  rw [genericPoint_spec] at hAll
  exact ⟨i,fun y ⟨x,hx⟩ => hx ▸ hAll (mem_univ x)⟩

#print axioms Support.schemeImage_subset_component

end

end Mumford.Coniveau
