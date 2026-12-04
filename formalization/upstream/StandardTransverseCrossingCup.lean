import MumfordUpstream.LocalRelativePathCocycle
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ExteriorCupCrossEvaluation

/-! The coordinate wall classes for the flat transverse crossing.
The product of the two unit jumps evaluates to one on the relative
product of the two increasing coordinate intervals. -/

namespace MumfordUpstream

open CategoryTheory Set
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ExteriorCupCrossEvaluation.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ExteriorCupSmallEvaluation.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.RelativeCrossNonvanishing.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.RelativeCrossSupport.Constructions
open scoped Simplicial

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := TopCat.of ℝ
private abbrev A : Set R := ({0} : Set ℝ)ᶜ

private theorem relativePointProjection_eq_zero {X : TopCat} {A₀ : Set X} (x : A₀) :
    (relativeScalarChainProjection ℚ X A₀).f 0
      (ChainDual.simplexChain (R := ℚ) (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm x.val)) = 0 := by
  let f := subspaceInclusion X A₀
  let z := ChainDual.simplexChain (R := ℚ) (TopCat.toSSet.obj (TopCat.of A₀)) (TopCat.toSSetObj₀Equiv.symm x)
  have hz : (scalarSubspaceChainInclusion ℚ X A₀).f 0 z =
      ChainDual.simplexChain (R := ℚ) (TopCat.toSSet.obj X) (TopCat.toSSetObj₀Equiv.symm x.val) := by
    change (simplicialScalarChainMap (R := ℚ) (TopCat.toSSet.map f)).f 0 z = _
    rw [show z = ChainDual.simplexChain (R := ℚ) (TopCat.toSSet.obj (TopCat.of A₀))
      (TopCat.toSSetObj₀Equiv.symm x) from rfl,
      simplicialScalarChainMap_simplex]
    rfl
  rw [← hz]
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (scalarSubspaceChainInclusion_projection ℚ X A₀) 0) z
  change ((scalarSubspaceChainInclusion ℚ X A₀).f 0 ≫ (relativeScalarChainProjection ℚ X A₀).f 0).hom z =
    (0 : (Evaluation.singularScalarChains (R := ℚ) (TopCat.of A₀)).X 0 ⟶
      (relativeScalarChains ℚ X A₀).X 0).hom z at h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h

/-- A singular path with both endpoints in the complementary subspace is
an actual relative cycle. -/
def relativePathCycle {X : TopCat} {S : Set X} (p : TopCat.I ⟶ X)
    (h₀ : p 0 ∈ S) (h₁ : p 1 ∈ S) :
    ChainRepresentatives.chainCycles (relativeScalarChains ℚ X S) 1 := by
  let π := relativeScalarChainProjection ℚ X S
  refine ⟨π.f 1 (periodEdge (R := ℚ) p), ?_⟩
  apply (ChainRepresentatives.mem_chainCycles_iff_succ _ 0 _).mpr
  have hcomm := ConcreteCategory.congr_hom (π.comm 1 0) (periodEdge (R := ℚ) p)
  simp only [ConcreteCategory.comp_apply] at hcomm
  change (relativeScalarChains ℚ X S).d 1 0 (π.f 1 (periodEdge (R := ℚ) p)) = 0
  rw [hcomm, periodEdge_boundary, map_sub]
  exact sub_eq_zero.mpr ((relativePointProjection_eq_zero ⟨p 1,h₁⟩).trans
    (relativePointProjection_eq_zero ⟨p 0,h₀⟩).symm)

/-- The affine interval from the left endpoint to the right endpoint, as
a singular path. -/
def coordinateIntervalPath (left right : ℝ) : TopCat.I ⟶ R :=
  TopCat.ofHom ⟨fun t => (right - left) * t.down.val + left,
    (continuous_const.mul (continuous_subtype_val.comp continuous_uliftDown)).add continuous_const⟩

theorem coordinateIntervalPath_zero (left right : ℝ) : coordinateIntervalPath left right 0 = left := by
  change (right - left) * 0 + left = left
  ring

theorem coordinateIntervalPath_one (left right : ℝ) : coordinateIntervalPath left right 1 = right := by
  change (right - left) * 1 + left = right
  ring

/-- The oriented coordinate interval represents this class in the
relative homology of the punctured real line. -/
def coordinateIntervalClass {left right : ℝ} (hl : left < 0) (hr : 0 < right) :
    relativeScalarHomology ℚ R A 1 :=
  ChainRepresentatives.chainClass _ 1
    (relativePathCycle (coordinateIntervalPath left right)
      (by rw [coordinateIntervalPath_zero]; exact hl.ne)
      (by rw [coordinateIntervalPath_one]; exact hr.ne'))

def coordinateStep (x : ℝ) : ℚ := if x < 0 then 0 else 1

theorem coordinateStep_constant (p : TopCat.I ⟶ TopCat.of A) :
    coordinateStep (p 1).val = coordinateStep (p 0).val := by
  let f : unitInterval → ℝ := fun s => (p (ULift.up s)).val
  have hF : Continuous f := continuous_subtype_val.comp (p.hom.continuous.comp continuous_uliftUp)
  have hC := (isPreconnected_range hF).ordConnected
  have hz : 0 ∉ Set.range f := by
    rintro ⟨s,hs⟩
    exact (p (ULift.up s)).property hs
  have hsame : f 0 < 0 ↔ f 1 < 0 := by
    constructor
    · intro hl
      by_contra hr
      exact hz (hC.out ⟨0,rfl⟩ ⟨1,rfl⟩
        (show (0 : ℝ) ∈ Icc (f 0) (f 1) from ⟨hl.le, le_of_not_gt hr⟩))
    · intro hl
      by_contra hr
      exact hz (hC.out ⟨1,rfl⟩ ⟨0,rfl⟩
        (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨hl.le, le_of_not_gt hr⟩))
  change (if f 1 < 0 then (0 : ℚ) else 1) = (if f 0 < 0 then 0 else 1)
  by_cases h : f 0 < 0
  · simp [h, hsame.mp h]
  · have h' : ¬ f 1 < 0 := fun hh => h (hsame.mpr hh)
    rw [if_neg h', if_neg h]

/-- The coordinate step defines a relative cocycle on the punctured-line
pair, with the stated value on any singular crossing edge. -/
theorem exists_coordinateWallCocycle :
    ∃ c : Representatives.cochainCocycles (relativeSingularCochains Q R A) 1,
      ∀ p : TopCat.I ⟶ R,
        relativeDegreewiseChainDualEquiv Q R A 1 c.val
          ((relativeScalarChainProjection ℚ R A).f 1 (periodEdge (R := ℚ) p)) =
        coordinateStep (p 1) - coordinateStep (p 0) :=
  exists_relativePathCocycle R A coordinateStep coordinateStep_constant

/-- The coordinate wall has unit jump on the oriented coordinate interval. -/
theorem exists_coordinateWallClass :
    ∃ a : relativeSingularCohomology Q R A 1,
      ∀ {left right : ℝ} (hl : left < 0) (hr : 0 < right),
        relativeHomologyEvaluation Q R A 1 a (coordinateIntervalClass hl hr) = 1 := by
  obtain ⟨c,hc⟩ := exists_coordinateWallCocycle
  refine ⟨Representatives.cochainClass _ 1 c, ?_⟩
  intro left right hl hr
  unfold coordinateIntervalClass
  rw [relativeHomologyEvaluation_class_class]
  dsimp only [relativePathCycle]
  change relativeDegreewiseChainDualEquiv Q R A 1 c.val
    ((relativeScalarChainProjection ℚ R A).f 1 (periodEdge (R := ℚ) (coordinateIntervalPath left right))) = 1
  rw [hc (coordinateIntervalPath left right), coordinateIntervalPath_zero, coordinateIntervalPath_one]
  simp [coordinateStep, hl, not_lt.mpr hr.le]

/-- In any wall pair, a path going from a negative to a positive
coordinate has unit evaluation against the pulled-back coordinate wall. -/
theorem exists_coordinateWall_pullback_evaluation {X : TopCat} {A₀ : Set X}
    (f : X ⟶ R) (hf : Set.MapsTo f A₀ A) :
    ∃ a : relativeSingularCohomology Q R A 1,
      ∀ (p : TopCat.I ⟶ X) (h₀ : p 0 ∈ A₀) (h₁ : p 1 ∈ A₀)
        (hNeg : f (p 0) < 0) (hPos : 0 < f (p 1)),
        relativeHomologyEvaluation Q X A₀ 1 (relativeSingularCohomologyMap Q f hf 1 a)
          (ChainRepresentatives.chainClass _ 1 (relativePathCycle p h₀ h₁)) = 1 := by
  obtain ⟨c,hc⟩ := exists_coordinateWallCocycle
  refine ⟨Representatives.cochainClass _ 1 c,?_⟩
  intro p h₀ h₁ hNeg hPos
  change relativeHomologyEvaluation Q X A₀ 1
    (HomologicalComplex.homologyMap (relativeSingularCochainsMap Q f hf) 1 (Representatives.cochainClass _ 1 c))
    (ChainRepresentatives.chainClass _ 1 (relativePathCycle p h₀ h₁)) = 1
  rw [RepresentativesNaturality.cochainClass_naturality,relativeHomologyEvaluation_class_class]
  dsimp only [relativePathCycle]
  rw [relativePathCocycle_pullback_evaluation f hf c p,hc]
  change coordinateStep (f (p 1)) - coordinateStep (f (p 0)) = 1
  simp [coordinateStep,hNeg,not_lt.mpr hPos.le]

private theorem isOpen_puncturedLine : IsOpen A := isClosed_singleton.isOpen_compl

private abbrev Plane := TopCat.of (ℝ × ℝ)
private abbrev A₁ : Set Plane := Prod.fst ⁻¹' A
private abbrev A₂ : Set Plane := Prod.snd ⁻¹' A
private abbrev coordinatePlaneFst : Plane ⟶ R := @TopCat.prodFst R R

private theorem coordinatePlaneFst_mapsTo : Set.MapsTo coordinatePlaneFst A₁ A := fun _ hx => hx

/-- The horizontal crossing in the plane through the origin. -/
def horizontalCrossingPath : TopCat.I ⟶ Plane :=
  TopCat.ofHom ⟨fun t => (coordinateIntervalPath (-1) 1 t, 0),
    (coordinateIntervalPath (-1) 1).hom.continuous.prodMk continuous_const⟩

private theorem convexSubspacePath {S : Set Plane} {x : A₁} {y : Plane}
    (hS : Convex ℝ S) (hSA : S ⊆ A₁) (hx : x.val ∈ S) (hy : y ∈ S) :
    ∃ p : TopCat.I ⟶ TopCat.of A₁, p 0 = x ∧ (p 1).val = y := by
  let j := (hS.isPathConnected ⟨x.val,hx⟩).joinedIn x.val hx y hy
  let p : TopCat.I ⟶ TopCat.of A₁ := TopCat.ofHom
    ⟨fun t => ⟨j.somePath t.down, hSA (j.somePath_mem t.down)⟩,
      (j.somePath.continuous.comp continuous_uliftDown).subtype_mk _⟩
  exact ⟨p,Subtype.ext j.somePath.source,j.somePath.target⟩

private theorem verticalWall_halfPlanes (x : A₁) :
    ∃ p : TopCat.I ⟶ TopCat.of A₁,
      p 0 = x ∧ ((p 1).val = horizontalCrossingPath 0 ∨
        (p 1).val = horizontalCrossingPath 1) := by
  let f := LinearMap.fst ℝ ℝ ℝ
  have h0 : horizontalCrossingPath 0 = ((-1 : ℝ),0) := by
    change (coordinateIntervalPath (-1) 1 0,0) = _
    rw [coordinateIntervalPath_zero]
  have h1 : horizontalCrossingPath 1 = ((1 : ℝ),0) := by
    change (coordinateIntervalPath (-1) 1 1,0) = _
    rw [coordinateIntervalPath_one]
  have hne : x.val.1 ≠ 0 := x.property
  rcases lt_or_gt_of_ne hne with h | h
  · have hS : Convex ℝ (f ⁻¹' Iio (0 : ℝ)) := (convex_Iio (𝕜 := ℝ) 0).linear_preimage f
    have hSA : f ⁻¹' Iio (0 : ℝ) ⊆ A₁ := fun z hz => (show z.1 < 0 from hz).ne
    have hy : ((-1 : ℝ),0) ∈ f ⁻¹' Iio (0 : ℝ) := by change (-1 : ℝ) < 0; norm_num
    obtain ⟨p,hp,he⟩ := convexSubspacePath hS hSA h hy
    exact ⟨p,hp,Or.inl (he.trans h0.symm)⟩
  · have hS : Convex ℝ (f ⁻¹' Ioi (0 : ℝ)) := (convex_Ioi (𝕜 := ℝ) 0).linear_preimage f
    have hSA : f ⁻¹' Ioi (0 : ℝ) ⊆ A₁ := fun z hz => (show 0 < z.1 from hz).ne'
    have hy : ((1 : ℝ),0) ∈ f ⁻¹' Ioi (0 : ℝ) := by change (0 : ℝ) < 1; norm_num
    obtain ⟨p,hp,he⟩ := convexSubspacePath hS hSA h hy
    exact ⟨p,hp,Or.inr (he.trans h1.symm)⟩

/-- On the plane cut by its vertical axis, the relative cohomology class
of any cocycle is its horizontal crossing coefficient times the pullback
of the normalized coordinate wall. -/
theorem exists_verticalWallClass_calibration :
    ∃ b : Representatives.cochainCocycles (relativeSingularCochains Q R A) 1,
      (∀ p : TopCat.I ⟶ R,
        relativeDegreewiseChainDualEquiv Q R A 1 b.val
          ((relativeScalarChainProjection ℚ R A).f 1 (periodEdge (R := ℚ) p)) =
        coordinateStep (p 1) - coordinateStep (p 0)) ∧
      ∀ c : Representatives.cochainCocycles (relativeSingularCochains Q Plane A₁) 1,
        Representatives.cochainClass _ 1 c =
        (relativeDegreewiseChainDualEquiv Q Plane A₁ 1 c.val
          ((relativeScalarChainProjection ℚ Plane A₁).f 1 (periodEdge (R := ℚ) horizontalCrossingPath))) •
        relativeSingularCohomologyMap Q coordinatePlaneFst coordinatePlaneFst_mapsTo
          1 (Representatives.cochainClass _ 1 b) := by
  obtain ⟨b,hb⟩ := exists_coordinateWallCocycle
  refine ⟨b,hb,?_⟩
  intro c
  let f := coordinatePlaneFst
  let hf := coordinatePlaneFst_mapsTo
  let b₁ := RepresentativesNaturality.cochainCocycleMap (relativeSingularCochainsMap Q f hf) 1 b
  have hOne : relativeDegreewiseChainDualEquiv Q Plane A₁ 1 b₁.val
      ((relativeScalarChainProjection ℚ Plane A₁).f 1 (periodEdge (R := ℚ) horizontalCrossingPath)) = 1 := by
    rw [relativePathCocycle_pullback_evaluation f hf b horizontalCrossingPath, hb]
    change coordinateStep (coordinateIntervalPath (-1) 1 1) -
      coordinateStep (coordinateIntervalPath (-1) 1 0) = 1
    rw [coordinateIntervalPath_one, coordinateIntervalPath_zero]
    norm_num [coordinateStep]
  have : ContractibleSpace (Set.univ : Set (ℝ × ℝ)) :=
    (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace
    ⟨(0,0), Set.mem_univ _⟩
  have : ContractibleSpace Plane := (Homeomorph.Set.univ (ℝ × ℝ)).symm.contractibleSpace
  have hScale := relativeWallClass_eq_smul_of_crossing_evaluation
    Plane A₁ horizontalCrossingPath verticalWall_halfPlanes c b₁ hOne
  exact hScale.trans (congrArg (_ • ·)
    (RepresentativesNaturality.cochainClass_naturality (relativeSingularCochainsMap Q f hf) 1 b).symm)

/-- The local rectangle for the transverse axes, represented in the genuine
relative singular homology of the punctured plane. These endpoints place
the origin in the interior of the right-then-up shuffle triangle. -/
def transverseSquareClass :
    relativeScalarHomology ℚ (TopCat.of (ℝ × ℝ)) (crossSupportComplement R R A A) 2 :=
  relativeHomologyCrossClass R R A A 1 1
    (coordinateIntervalClass (by norm_num : (-2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (coordinateIntervalClass (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 2))

/-- The supported cup of the two coordinate wall classes evaluates to one
on the oriented transverse square. -/
theorem exists_transverseAxesCup_evaluation_eq_one :
    ∃ a : relativeSingularCohomology Q R A 1,
      (∀ {left right : ℝ} (hl : left < 0) (hr : 0 < right),
        relativeHomologyEvaluation Q R A 1 a (coordinateIntervalClass hl hr) = 1) ∧
      relativeHomologyEvaluation Q (TopCat.of (ℝ × ℝ)) (crossSupportComplement R R A A) 2
        (relativeExteriorCup R R A A isOpen_puncturedLine isOpen_puncturedLine 1 1 a a)
        transverseSquareClass = 1 := by
  obtain ⟨a,ha⟩ := exists_coordinateWallClass
  refine ⟨a,ha,?_⟩
  have hx := ha (by norm_num : (-2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
  have hy := ha (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 2)
  exact (relativeExteriorCup_cross_evaluation R R A A isOpen_puncturedLine isOpen_puncturedLine 1 1 a a
    _ _).trans (by rw [hx, hy, one_mul])

#print axioms relativePathCycle
#print axioms exists_coordinateWallCocycle
#print axioms exists_coordinateWallClass
#print axioms exists_coordinateWall_pullback_evaluation
#print axioms exists_verticalWallClass_calibration
#print axioms exists_transverseAxesCup_evaluation_eq_one

end

end MumfordUpstream
