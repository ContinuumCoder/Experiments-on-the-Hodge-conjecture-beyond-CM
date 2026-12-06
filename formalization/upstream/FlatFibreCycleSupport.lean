import MumfordUpstream.PolynomialFlatFibreFundamentalCycle

/-! Every point occurring in the top cycle of a principal fibre
specializes from a component occurring in the total family cycle. -/

namespace MumfordUpstream.PolynomialFlatFibreFundamentalCycle

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MumfordUpstream.CurveFlatFamilyFundamentalCycle
open MumfordUpstream.PolynomialFibrePrincipalOpen
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Line := Spec (.of ℂ[X])
private abbrev CS := Over ProjectiveSpace.complexBase
private abbrev grade {V : Scheme} (f : V ⟶ ProjectiveSpace.complexBase) (z : V) :=
  SupportDimension.supportTranscendenceDimension (irreducibleSetEquivPoints.symm z) f

/-- The generic point of a support of the fibre fundamental cycle lies
on a support of the total fundamental cycle of the corresponding grade. -/
theorem exists_totalSupport_of_principal_fibre_cycle_support
    {X F : CS} [IsIntegral X.left] [IsNoetherian X.left] [LocallyOfFiniteType X.hom]
    (I : X.left.IdealSheafData) [IsNoetherian I.subscheme]
    (f : X.left ⟶ Line) [Flat f] [Flat (I.subschemeι ≫ f)]
    {c : ℂ} (i : F ⟶ X) [IsClosedImmersion i.left]
    [IsNoetherian (I.comap i.left).subscheme] (h : IsPullback i.left F.hom f (evalPoint c))
    (d : ℕ) (hd : ∀ C : irreducibleComponents (I.comap i.left).subscheme,
      grade F.hom (componentPoint F (I.comap i.left) C) ≤ d)
    (z : SchemeDimensionCyclePoint F.hom d) (hz : z ∈ (subschemeCycle F (I.comap i.left) d).support) :
    ∃ x ∈ (subschemeCycle X I (d + 1)).support, x.val ⤳ i.left z.val := by
  classical
  rw [← principal_fibre_cycle I f i h d hd] at hz
  let s := f.appTop (equation c)
  let b := principalFibreCycle i s d
  have hn : (Finsupp.linearCombination ℚ b (subschemeCycle X I (d + 1))) z ≠ 0 :=
    Finsupp.mem_support_iff.mp hz
  obtain ⟨x,hx,hxz⟩ : ∃ x ∈ (subschemeCycle X I (d + 1)).support, b x z ≠ 0 := by
    by_contra! hzero
    apply hn
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero (fun x hx => by rw [Finsupp.smul_apply, hzero x hx, smul_zero])
  refine ⟨x,hx,?_⟩
  let D := irreducibleSetEquivPoints.symm x.val
  rw [specializes_iff_mem_closure]
  change i.left z.val ∈ (D : Set X.left)
  by_contra hd₀
  apply hxz
  let z' : SchemeDimensionCyclePoint X.hom d :=
    ⟨i.left z.val, (Closed.PointClosureDimension.dimension i.left X.hom z.val).symm.trans
      ((congrArg (fun g => grade g z.val) i.w).trans z.property)⟩
  unfold b
  rw [principalFibreCycle_apply]
  change Principal.CartierFiber.BundleCycles.principalCartierGradedCycle s X.hom d x z' = 0
  rw [← Open.CycleRestriction.BundleCycles.schemeDimensionCycleInclusion_apply X.hom d _ z']
  have hDiv := congrArg (fun u : X.left →₀ ℚ => u z'.val)
    (schemeGradedPrincipalDivisor_push X.hom d D x.property
      (Principal.CartierCycle.BundleCycles.supportRegularFunction s D))
  change _ = Principal.CartierCycle.BundleCycles.principalCartierPointCycle s D (i.left z.val) at hDiv
  change _ = 0
  refine hDiv.trans ?_
  have hRange : i.left z.val ∉ Set.range (reducedSupportι D) := by rwa [range_reducedSupportι]
  unfold Principal.CartierCycle.BundleCycles.principalCartierPointCycle schemePrincipalPointDivisor
  exact Finsupp.embDomain_of_notMem_range _ _ _ hRange

#print axioms exists_totalSupport_of_principal_fibre_cycle_support

end
end MumfordUpstream.PolynomialFlatFibreFundamentalCycle
