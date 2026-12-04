import MumfordUpstream.CubicFamilyRegularAmbient

/-! Topological purity away from the two moving singular sections, with the
actual cubic equation as the complex normal coordinate. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteComplexLocalPurity.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev tangentCoordinates {ι : Type} (i : ι) := {j : ι // j ≠ i} → ℂ

theorem cubicFamilyClosedInclusion_range (q : CubicPlaneParameter) :
    range (cubicFamilyClosedInclusion q) = cubicAnalyticLocus (coefficients q.rows q.2) := by
  ext z
  exact ⟨by rintro ⟨a,rfl⟩; exact a.property, fun h => ⟨⟨z,h⟩,rfl⟩⟩

/-- The five affine coordinates at a regular point admit a centered normal
pair whose normal coordinate is exactly the dehomogenized cubic equation. -/
theorem cubicFamilyEquationNormalPair (q : CubicPlaneParameter) (a : CubicFamilyFibre q)
    (hJ : a.val ∉ cubicProjectiveJacobianLocus (coefficients q.rows q.2)) :
    ∃ (b : Bool) (p : Fin 5) (i : ProjectivePatchIndex p)
      (N : ImmersionNormalPair (tangentCoordinates i) ℂ (cubicFamilyClosedInclusion q) a),
      ∀ y ∈ N.neighborhood, ∃ z, projectivePatchMap b p z = y ∧
        (N.ambientChart y).2 = eval (dehomogenizedLift p z) (cubicAnalyticChartPolynomial (coefficients q.rows q.2) b) := by
  let A := coefficients q.rows q.2
  obtain ⟨b,p,u,i,e,hu,he,hEq⟩ := cubic_localEquationChart_of_not_projectiveJacobian A a.property hJ
  let v := projectivePatchMap b p
  let g := (projectivePatchMap_isOpenEmbedding b p).toOpenPartialHomeomorph v
  let f := g.symm.trans e
  have hg : u ∈ g.source := by simp [g]
  have hBack : g.symm a.val = u := hu ▸ g.left_inv hg
  have hPoint : a.val ∈ g.target := hu ▸ g.map_source hg
  have hf : a.val ∈ f.source := by
    refine ⟨hPoint,?_⟩
    change g.symm a.val ∈ e.source
    rwa [hBack]
  have hf₀ : f a.val i = 0 := by
    change e (g.symm a.val) i = 0
    rw [hBack, hEq]
    exact (projectivePatchMap_mem_cubicAnalyticLocus_iff A b p u).mp (hu ▸ a.property)
  have hRange (y : CompactAmbient) (hy : y ∈ f.source) :
      y ∈ range (cubicFamilyClosedInclusion q) ↔ f y i = 0 := by
    change y ∈ range (cubicFamilyClosedInclusion q) ↔ e (g.symm y) i = 0
    rw [cubicFamilyClosedInclusion_range, hEq]
    have hh : v (g.symm y) = y := g.right_inv hy.1
    exact (Iff.of_eq (congrArg (fun z => z ∈ cubicAnalyticLocus A) hh).symm).trans
      (projectivePatchMap_mem_cubicAnalyticLocus_iff A b p (g.symm y))
  obtain ⟨N,hSource,hNormal⟩ := relativeNormalPairOfChart_normal (cubicFamilyClosedInclusion q) a i f hf hf₀ hRange
  refine ⟨b,p,i,N,fun y hy => ⟨g.symm y,g.right_inv (hSource (N.neighborhood_subset_source hy)).1,?_⟩⟩
  exact (hNormal y).trans (hEq (g.symm y))

abbrev cubicFamilyRelativeCohomologyStalk (q : CubicPlaneParameter) (a : CubicFamilyFibre q) (n : ℕ) :=
  (relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) (TopCat.of CompactAmbient)
    (range (cubicFamilyClosedInclusion q))ᶜ n).stalk (cubicFamilyClosedInclusion q a)

/-- Away from the Jacobian locus the actual relative cohomology stalk
vanishes outside the real normal degree. -/
theorem cubicFamilyRelativeCohomologyStalk_isZero (q : CubicPlaneParameter) (a : CubicFamilyFibre q)
    (hJ : a.val ∉ cubicProjectiveJacobianLocus (coefficients q.rows q.2)) (n : ℕ) (hn : n ≠ 2) :
    IsZero (cubicFamilyRelativeCohomologyStalk q a n) := by
  obtain ⟨_,_,_,N,_⟩ := cubicFamilyEquationNormalPair q a hJ
  exact N.relativeCohomologyStalk_isZero n (by simpa using hn)

def cubicFamilyRelativeCohomologyStalk_twoIso (q : CubicPlaneParameter) (a : CubicFamilyFibre q)
    (hJ : a.val ∉ cubicProjectiveJacobianLocus (coefficients q.rows q.2)) :
    cubicFamilyRelativeCohomologyStalk q a 2 ≅ ModuleCat.of ℚ ℚ := by
  apply Classical.choice
  obtain ⟨_,_,_,N,_⟩ := cubicFamilyEquationNormalPair q a hJ
  exact ⟨by simpa only [Module.finrank_self, mul_one] using N.rationalStalkTopCohomologyIso⟩

#print axioms cubicFamilyEquationNormalPair
#print axioms cubicFamilyRelativeCohomologyStalk_isZero

end

end MumfordUpstream.CubicAmbientTopology
