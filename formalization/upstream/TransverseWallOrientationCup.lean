import MumfordUpstream.TransverseTriangleSubdivision
import MumfordUpstream.StandardTransverseCrossingCup
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.SupportCup
import OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexLocalTopHomology

/-! The two oriented coordinate-wall classes evaluate to one on the
native positive local orientation. -/

namespace MumfordUpstream.TransverseSquareOrientation

open CategoryTheory
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.HomologyWithSupports.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexLocalTopHomology.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.SupportCup.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.LocalHomology
open OAI.AlgebraicTopology.Products
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := TopCat.toSSet.obj E
abbrev WallCocycle (j : Fin 2) :=
  Representatives.cochainCocycles (relativeSingularCochains Q E (wallComplement j)) 1

private abbrev absoluteWallCochain (j : Fin 2) (c : WallCocycle j) :=
  (relativeCochainInclusion Q E (wallComplement j)).f 1 c.val

private theorem coordinateStep_constant_on_wallComplement (j : Fin 2)
    (p : TopCat.I ⟶ TopCat.of (wallComplement j)) :
    coordinateStep ((p 1).val j) = coordinateStep ((p 0).val j) := by
  let g : TopCat.of (wallComplement j) ⟶ TopCat.of ({0}ᶜ : Set ℝ) :=
    TopCat.ofHom ⟨fun x => ⟨x.val j,x.property⟩,
      ((continuous_apply j).comp continuous_subtype_val).subtype_mk _⟩
  exact coordinateStep_constant (p ≫ g)

private theorem affineEdge_zero (x y : RealPlane) :
    (TopCat.toSSetObj₁Equiv (affinePlaneSimplex ![x,y])) 0 = x := by
  rw [TopCat.toSSetObj₁Equiv_apply_zero, affinePlaneSimplex_face]
  ext j
  change E.toSSetObjEquiv _ (affinePlaneSimplex (![x,y] ∘ (1 : Fin 2).succAbove)) default j = _
  rw [affinePlaneSimplex_eval, Fin.sum_univ_one]
  have h := (default : Convexity.StdSimplex ℝ (Fin 1)).total_of_fintype
  rw [Fin.sum_univ_one] at h
  rw [h, one_mul]
  rfl

private theorem affineEdge_one (x y : RealPlane) :
    (TopCat.toSSetObj₁Equiv (affinePlaneSimplex ![x,y])) 1 = y := by
  rw [TopCat.toSSetObj₁Equiv_apply_one, affinePlaneSimplex_face]
  ext j
  change E.toSSetObjEquiv _ (affinePlaneSimplex (![x,y] ∘ (0 : Fin 2).succAbove)) default j = _
  rw [affinePlaneSimplex_eval, Fin.sum_univ_one]
  have h := (default : Convexity.StdSimplex ℝ (Fin 1)).total_of_fintype
  rw [Fin.sum_univ_one] at h
  rw [h, one_mul]
  rfl

/-- Normalization by the oriented endpoint jumps on affine edges. -/
def HasAffineWallJumps (j : Fin 2) (c : WallCocycle j) : Prop :=
  ∀ x y : RealPlane,
    Coefficients.simplicialEvaluation K Q (affinePlaneSimplex ![x,y]) (absoluteWallCochain j c) =
      coordinateStep (y j) - coordinateStep (x j)

theorem exists_wallCocycle_with_pathJumps (j : Fin 2) : ∃ c : WallCocycle j,
    HasAffineWallJumps j c ∧
    ∀ p : TopCat.I ⟶ E,
      relativeDegreewiseChainDualEquiv Q E (wallComplement j) 1 c.val
        ((relativeScalarChainProjection ℚ E (wallComplement j)).f 1
          (periodEdge (R := ℚ) p)) =
        coordinateStep ((p 1) j) - coordinateStep ((p 0) j) := by
  obtain ⟨c,hc⟩ := exists_relativePathCocycle E (wallComplement j)
    (fun x => coordinateStep (x j)) (coordinateStep_constant_on_wallComplement j)
  refine ⟨c,?_,hc⟩
  intro x y
  let p := TopCat.toSSetObj₁Equiv (affinePlaneSimplex ![x,y])
  have h := hc p
  rw [relativeDegreewiseChainDualEquiv_projection, affineEdge_zero, affineEdge_one] at h
  change ChainDual.singularDegreewiseChainDualEquiv Q E 1 (absoluteWallCochain j c)
    (ChainDual.simplexChain (R := ℚ) K (TopCat.toSSetObj₁Equiv.symm
      (TopCat.toSSetObj₁Equiv (affinePlaneSimplex ![x,y])))) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact (ChainDual.degreewiseChainDualEquiv_simplex K Q _ _).symm.trans h

theorem exists_affineWallCocycle (j : Fin 2) : ∃ c : WallCocycle j, HasAffineWallJumps j c := by
  obtain ⟨c,hc,_⟩ := exists_wallCocycle_with_pathJumps j
  exact ⟨c,hc⟩

private theorem frontFace_affinePlane (x y z : RealPlane) :
    SimplexFaceIdentities.frontFace K 1 1 (affinePlaneSimplex ![x,y,z]) =
      affinePlaneSimplex ![x,y] := by
  have hi : SimplexFaceIdentities.frontInclusion 1 1 = SimplexCategory.δ (2 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  rw [SimplexFaceIdentities.frontFace_def, hi]
  change K.δ 2 (affinePlaneSimplex ![x,y,z]) = _
  rw [affinePlaneSimplex_face]
  rfl

private theorem backFace_affinePlane (x y z : RealPlane) :
    SimplexFaceIdentities.backFace K 1 1 (affinePlaneSimplex ![x,y,z]) =
      affinePlaneSimplex ![y,z] := by
  have hi : SimplexFaceIdentities.backInclusion 1 1 = SimplexCategory.δ (0 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  rw [SimplexFaceIdentities.backFace_def, hi]
  change K.δ 0 (affinePlaneSimplex ![x,y,z]) = _
  rw [affinePlaneSimplex_face]
  rfl

/-- Native relative evaluation on the two triangles representing the
local orientation, with the coordinate order fixed. -/
theorem wallCup_subdividedTriangle_evaluation (c : WallCocycle 0) (d : WallCocycle 1)
    (hc : HasAffineWallJumps 0 c) (hd : HasAffineWallJumps 1 d) :
      RelativeUniversalCoefficient.relativeRationalHomologyEvaluation E
        (wallComplement 0 ∪ wallComplement 1) 2
        (twoSupportCohomologyCup E (wallComplement 0) (wallComplement 1)
          (wallComplement_isOpen 0) (wallComplement_isOpen 1) 1 1
          (Representatives.cochainClass _ 1 c) (Representatives.cochainClass _ 1 d))
        ((binarySmallComplementHomologyIso E (wallComplement 0) (wallComplement 1)
          (wallComplement_isOpen 0) (wallComplement_isOpen 1) 2).hom
          (ChainRepresentatives.chainClass _ 2 ⟨_,subdividedTriangle_small_cycle⟩)) = 1 := by
  change ∀ x y : RealPlane, _ = _ at hc hd
  rw [twoSupportCup_small_projection_cup E (wallComplement 0) (wallComplement 1)
    (wallComplement_isOpen 0) (wallComplement_isOpen 1) 1 1 c d
    subdividedTriangle subdividedTriangle_small_cycle]
  have h (x y z : RealPlane) :
      ChainDual.singularDegreewiseChainDualEquiv Q E 2
        (Cup.singularCup E (absoluteWallCochain 0 c) (absoluteWallCochain 1 d))
        (IntegralCapCoefficients.integralToScalarSingular (R := ℚ) E 2
          (simplexZ (affinePlaneSimplex ![x,y,z]))) =
        (coordinateStep (y 0) - coordinateStep (x 0)) *
          (coordinateStep (z 1) - coordinateStep (y 1)) := by
    change ChainDual.degreewiseChainDualEquiv K Q 2 (Cup.cup K
      (absoluteWallCochain 0 c) (absoluteWallCochain 1 d))
        (IntegralCapCoefficients.integralToScalarSimplicial (R := ℚ) K 2
          (ChainDual.simplexChain (R := ℤ) K (affinePlaneSimplex ![x,y,z]))) = _
    rw [IntegralCapCoefficients.integralToScalarSimplicial_simplex,
      ChainDual.degreewiseChainDualEquiv_simplex]
    have he := Cup.evaluation_cup (R := ℚ) K (p := 1) (q := 1)
      (absoluteWallCochain 0 c) (absoluteWallCochain 1 d) (affinePlaneSimplex ![x,y,z])
    rw [frontFace_affinePlane, backFace_affinePlane, hc, hd] at he
    exact he
  simp only [subdividedTriangle, map_add]
  change _ = (1 : ℚ)
  rw [show firstTriangle = affinePlaneSimplex ![cornerA,cornerB,edgeMidpoint] from rfl,
    show secondTriangle = affinePlaneSimplex ![cornerB,cornerC,edgeMidpoint] from rfl, h, h]
  norm_num [coordinateStep,cornerA,cornerB,cornerC,edgeMidpoint]

/-- Evaluation of the two supported coordinate classes on the original
integral local orientation of the punctured plane. -/
theorem wallCup_standardLocalClass_evaluation (c : WallCocycle 0) (d : WallCocycle 1)
    (hc : HasAffineWallJumps 0 c) (hd : HasAffineWallJumps 1 d) :
      let U := wallComplement 0 ∪ wallComplement 1
      let P := ({0}ᶜ : Set E)
      let h : Set.MapsTo (𝟙 E) P U := fun x hx => by
        change x ∈ wallComplement 0 ∪ wallComplement 1
        rw [wallComplement_union]
        exact hx
      RelativeUniversalCoefficient.relativeRationalHomologyEvaluation E P 2
        (relativeSingularCohomologyMap Q (𝟙 E) h 2
          (twoSupportCohomologyCup E (wallComplement 0) (wallComplement 1)
            (wallComplement_isOpen 0) (wallComplement_isOpen 1) 1 1
            (Representatives.cochainClass _ 1 c) (Representatives.cochainClass _ 1 d)))
        (OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℤ 2) = 1 := by
  have hcd := wallCup_subdividedTriangle_evaluation c d hc hd
  dsimp only
  let U := wallComplement 0 ∪ wallComplement 1
  let P := ({0}ᶜ : Set E)
  let h₁ : Set.MapsTo (𝟙 E) U P := fun x hx => by
    change x ∈ ({0}ᶜ : Set E)
    rw [← wallComplement_union]
    exact hx
  let h₂ : Set.MapsTo (𝟙 E) P U := fun x hx => by
    change x ∈ wallComplement 0 ∪ wallComplement 1
    rw [wallComplement_union]
    exact hx
  let B := binarySmallComplementToRelative E (wallComplement 0) (wallComplement 1)
  let z := ChainRepresentatives.chainClass _ 2 ⟨_,subdividedTriangle_small_cycle⟩
  let Z := (HomologicalComplex.homologyMap B 2) z
  let M₁ := relativeScalarChainsMap ℤ (𝟙 E) h₁
  let M₂ := relativeScalarChainsMap ℤ (𝟙 E) h₂
  have he : (HomologicalComplex.homologyMap M₁ 2) Z =
      OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℤ 2 := by
    have h := subdividedTriangle_represents_standardLocalClass
    change (HomologicalComplex.homologyMap (B ≫ M₁) 2) z = _ at h
    rw [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] at h
    exact h
  let γ := twoSupportCohomologyCup E (wallComplement 0) (wallComplement 1)
    (wallComplement_isOpen 0) (wallComplement_isOpen 1) 1 1
    (Representatives.cochainClass _ 1 c) (Representatives.cochainClass _ 1 d)
  change RelativeUniversalCoefficient.relativeRationalHomologyEvaluation E P 2
    (relativeSingularCohomologyMap Q (𝟙 E) h₂ 2 γ) _ = 1
  rw [← he]
  have hNat := RelativeUniversalCoefficient.relativeRationalHomologyEvaluation_naturality
    (𝟙 E) h₂ 2 γ ((HomologicalComplex.homologyMap M₁ 2) Z)
  refine hNat.trans ?_
  change RelativeUniversalCoefficient.relativeRationalHomologyEvaluation E U 2 γ
    ((HomologicalComplex.homologyMap M₂ 2) ((HomologicalComplex.homologyMap M₁ 2) Z)) = 1
  have hId : M₁ ≫ M₂ = 𝟙 _ := by
    dsimp only [M₁,M₂]
    rw [relativeScalarChainsMap_comp]
    exact relativeScalarChainsMap_id ℤ E U
  have hz : (HomologicalComplex.homologyMap M₂ 2) ((HomologicalComplex.homologyMap M₁ 2) Z) = Z := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, hId,
      HomologicalComplex.homologyMap_id, ConcreteCategory.id_apply]
  rw [hz]
  exact hcd

#print axioms wallCup_subdividedTriangle_evaluation
#print axioms wallCup_standardLocalClass_evaluation

/-- The class furnished by the explicit local simplex is a nonzero
multiple of the model generator that normalizes the intrinsic compact
orientation. The multiple is fixed in the model plane. -/
theorem exists_complexStandardLocalClass_eq_integer_smul :
    ∃ n : ℤ, n ≠ 0 ∧
      ComplexClass.Singular.standardComplexLocalClass ℤ 1 =
        n • (complexNormalTopLocalHomologyEquiv 1).symm 1 := by
  obtain ⟨c,hc⟩ := exists_affineWallCocycle 0
  obtain ⟨d,hd⟩ := exists_affineWallCocycle 1
  have hReal : OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℤ 2 ≠ 0 := by
    intro hz
    have he := wallCup_standardLocalClass_evaluation c d hc hd
    dsimp only at he
    rw [hz,map_zero] at he
    exact zero_ne_one he
  let L := ComplexClass.Singular.standardComplexRealRelativeHomologyIso ℤ 1
  let e : OAI.AlgebraicTopology.Singular.Cohomology.RelativeHomology ℤ
      (FundamentalClass.Singular.puncturedPair ℂ 1) 2 ≃ₗ[ℤ] ℤ := complexNormalTopLocalHomologyEquiv 1
  let z := ComplexClass.Singular.standardComplexLocalClass ℤ 1
  have hz : z ≠ 0 := by
    intro h
    have hL : L.hom z =
        OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℤ 2 :=
      L.inv_hom_id_apply _
    rw [h,map_zero] at hL
    exact hReal hL.symm
  refine ⟨e z, e.map_ne_zero_iff.mpr hz, ?_⟩
  change z = e z • e.symm 1
  apply e.injective
  calc
    e z = (e z) • (1 : ℤ) := (mul_one (e z)).symm
    _ = e (e z • e.symm 1) := ((map_zsmul e.toAddEquiv (e z) (e.symm 1)).trans
      (congrArg ((e z) • ·) (e.apply_symm_apply 1))).symm

#print axioms exists_complexStandardLocalClass_eq_integer_smul

end

end MumfordUpstream.TransverseSquareOrientation
