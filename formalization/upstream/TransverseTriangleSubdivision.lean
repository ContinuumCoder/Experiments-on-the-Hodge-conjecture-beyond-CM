import MumfordUpstream.TransverseSquareOrientation
import OAI.AlgebraicTopology.FundamentalClass.SimplexCycles
import OAI.AlgebraicTopology.Singular.SubdivisionAffine
import OAI.AlgebraicGeometry.CycleClass.Geometric.HomologyWithSupports

/-! Subdivide the positively oriented local triangle along the only edge
that crosses both coordinate hyperplanes. The new boundary lies in the
binary small-chain complex for the two wall complements. -/

namespace MumfordUpstream.TransverseSquareOrientation

open CategoryTheory Set
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Singular
open OAI.AlgebraicTopology.FundamentalClass.LocalSimplex.IntegrationGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.HomologyWithSupports.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev E := TopCat.of RealPlane

def wallComplement (j : Fin 2) : Set E := {x | x j ≠ 0}

theorem wallComplement_isOpen (j : Fin 2) : IsOpen (wallComplement j) :=
  isClosed_singleton.isOpen_compl.preimage (continuous_apply j)

theorem wallComplement_union :
    wallComplement 0 ∪ wallComplement 1 = ({0}ᶜ : Set E) := by
  ext x
  change x 0 ≠ 0 ∨ x 1 ≠ 0 ↔ x ≠ 0
  rw [← not_and_or]
  apply not_congr
  exact ⟨fun ⟨h₀,h₁⟩ => by ext j; fin_cases j <;> assumption,
    fun h => ⟨congr_fun h 0, congr_fun h 1⟩⟩

private def affineMap {n : ℕ} (v : Fin (n+1) → RealPlane)
    (t : Convexity.StdSimplex ℝ (Fin (n+1))) : RealPlane :=
  fun j => ∑ i, t.weights i * v i j

def affinePlaneSimplex {n : ℕ} (v : Fin (n+1) → RealPlane) : (TopCat.toSSet.obj E) _⦋n⦌ :=
  (E.toSSetObjEquiv _).symm ⟨affineMap v, continuous_pi fun _j =>
    continuous_finsetSum _ fun i _ =>
      (Convexity.StdSimplex.continuous_weights_apply ℝ i).mul continuous_const⟩

theorem affinePlaneSimplex_eval {n : ℕ} (v : Fin (n+1) → RealPlane)
    (t : Convexity.StdSimplex ℝ (Fin (n+1))) (j : Fin 2) :
    E.toSSetObjEquiv _ (affinePlaneSimplex v) t j = ∑ i, t.weights i * v i j := by
  simp [affinePlaneSimplex, affineMap]

theorem affinePlaneSimplex_face {n : ℕ} (v : Fin (n+2) → RealPlane) (i : Fin (n+2)) :
    (TopCat.toSSet.obj E).δ i (affinePlaneSimplex v) = affinePlaneSimplex (v ∘ i.succAbove) := by
  apply (E.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  funext j
  rw [TopCat.toSSetObjEquiv_δ_apply, affinePlaneSimplex_eval, affinePlaneSimplex_eval,
    i.sum_univ_succAbove (fun k => (Convexity.StdSimplex.map i.succAbove t).weights k * v k j)]
  simp only [OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.stdSimplex_map_succAbove_self_zero,
    zero_mul, zero_add, OAI.AlgebraicTopology.Singular.SubdivisionAffine.stdSimplex_map_apply_injective
      i.succAbove i.succAbove_right_injective, Function.comp_apply]

def cornerA : RealPlane := ![-2, -1]
def cornerB : RealPlane := ![1, -1]
def cornerC : RealPlane := ![1, 2]
def edgeMidpoint : RealPlane := ![-(1/2), 1/2]

def triangle : (TopCat.toSSet.obj E) _⦋2⦌ := affinePlaneSimplex ![cornerA, cornerB, cornerC]
def firstTriangle : (TopCat.toSSet.obj E) _⦋2⦌ := affinePlaneSimplex ![cornerA, cornerB, edgeMidpoint]
def secondTriangle : (TopCat.toSSet.obj E) _⦋2⦌ := affinePlaneSimplex ![cornerB, cornerC, edgeMidpoint]
def edgeTriangle : (TopCat.toSSet.obj E) _⦋2⦌ := affinePlaneSimplex ![cornerA, cornerC, edgeMidpoint]
def subdivisionTetrahedron : (TopCat.toSSet.obj E) _⦋3⦌ :=
  affinePlaneSimplex ![cornerA, cornerB, cornerC, edgeMidpoint]

abbrev simplexZ {n : ℕ} (v : (TopCat.toSSet.obj E) _⦋n⦌) : (integralSingularChains E).X n :=
  ChainDual.simplexChain (R := ℤ) (TopCat.toSSet.obj E) v

theorem triangle_is_image_of_standardSimplex :
    (TopCat.toSSet.map (TopPair.Hom.fst trianglePairMap)).app _
      (OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardSingularSimplex 2) =
      triangle := by
  apply (E.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  funext j
  change (TopPair.Hom.fst trianglePairMap
    (OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardAffineSimplex 2 t)) j = _
  rw [trianglePairMap_standardAffineSimplex, triangle, affinePlaneSimplex_eval, Fin.sum_univ_three]
  fin_cases j <;> simp [cornerA,cornerB,cornerC] <;> ring

def subdividedTriangle : (integralSingularChains E).X 2 := simplexZ firstTriangle + simplexZ secondTriangle

private theorem subdivisionTetrahedron_boundary :
    (integralSingularChains E).d 3 2 (simplexZ subdivisionTetrahedron) =
      simplexZ secondTriangle - simplexZ edgeTriangle + simplexZ firstTriangle - simplexZ triangle := by
  let K := TopCat.toSSet.obj E
  have h := ChainDual.simplexChain_boundary (R := ℤ) K (n := 2) subdivisionTetrahedron
  rw [Fin.sum_univ_four] at h
  have hFace (i : Fin 4) : K.δ i subdivisionTetrahedron =
      (![secondTriangle,edgeTriangle,firstTriangle,triangle] : Fin 4 → K _⦋2⦌) i := by
    change (TopCat.toSSet.obj E).δ i (affinePlaneSimplex ![cornerA,cornerB,cornerC,edgeMidpoint]) = _
    rw [affinePlaneSimplex_face]
    fin_cases i <;> rfl
  rw [hFace 0, hFace 1, hFace 2, hFace 3] at h
  change (ChainDual.simplicialScalarChains (R := ℤ) K).d 3 2
    (ChainDual.simplexChain (R := ℤ) K subdivisionTetrahedron) = _
  rw [h]
  change _ = ChainDual.simplexChain (R := ℤ) K secondTriangle -
    ChainDual.simplexChain (R := ℤ) K edgeTriangle + ChainDual.simplexChain (R := ℤ) K firstTriangle -
    ChainDual.simplexChain (R := ℤ) K triangle
  norm_num [sub_eq_add_neg]

private theorem edgeTriangle_misses_origin (t : Convexity.StdSimplex ℝ (Fin 3)) :
    E.toSSetObjEquiv _ edgeTriangle t ∈ ({0}ᶜ : Set E) := by
  intro h
  have h₀ := congr_fun (Set.mem_singleton_iff.mp h) 0
  have h₁ := congr_fun (Set.mem_singleton_iff.mp h) 1
  rw [edgeTriangle, affinePlaneSimplex_eval, Fin.sum_univ_three] at h₀ h₁
  have hs := t.total_of_fintype
  rw [Fin.sum_univ_three] at hs
  norm_num [cornerA,cornerC,edgeMidpoint] at h₀ h₁
  change _ = (0 : ℝ) at h₀ h₁
  linarith

/-- The two new triangles represent the positive triangle modulo the
complement of the origin. -/
theorem subdividedTriangle_relative_difference :
    (relativeChainProjection E ({0}ᶜ : Set E)).f 2 (subdividedTriangle - simplexZ triangle) =
      (relativeSingularChains E ({0}ᶜ : Set E)).d 3 2
        ((relativeChainProjection E ({0}ᶜ : Set E)).f 3 (simplexZ subdivisionTetrahedron)) := by
  let π := relativeChainProjection E ({0}ᶜ : Set E)
  have h := ConcreteCategory.congr_hom (π.comm 3 2).symm (simplexZ subdivisionTetrahedron)
  simp only [ConcreteCategory.comp_apply] at h
  change π.f 2 ((integralSingularChains E).d 3 2 (simplexZ subdivisionTetrahedron)) = _ at h
  rw [subdivisionTetrahedron_boundary, map_sub, map_add, map_sub,
    relativeProjection_simplex_zero _ _ edgeTriangle_misses_origin, sub_zero] at h
  simp only [subdividedTriangle, map_sub, map_add]
  simpa only [add_comm] using h

private theorem affineEdge_mem_wallComplement (x y : RealPlane) (j : Fin 2)
    (hSign : 0 < x j ∧ 0 < y j ∨ x j < 0 ∧ y j < 0)
    (t : Convexity.StdSimplex ℝ (Fin 2)) :
    E.toSSetObjEquiv _ (affinePlaneSimplex ![x,y]) t ∈ wallComplement j := by
  change E.toSSetObjEquiv _ (affinePlaneSimplex ![x,y]) t j ≠ 0
  rw [affinePlaneSimplex_eval, Fin.sum_univ_two]
  change t.weights 0 * x j + t.weights 1 * y j ≠ 0
  have h₀ := t.weights_nonneg 0
  have h₁ := t.weights_nonneg 1
  have hs := t.total_of_fintype
  rw [Fin.sum_univ_two] at hs
  rcases eq_or_lt_of_le h₀ with h | h
  · have h' : t.weights 1 = 1 := by linarith
    rw [← h, h', zero_mul, one_mul, zero_add]
    exact hSign.elim (fun e => ne_of_gt e.2) (fun e => ne_of_lt e.2)
  · rcases hSign with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos h hx)
        (mul_nonneg h₁ hy.le))
    · exact ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx)
        (mul_nonpos_of_nonneg_of_nonpos h₁ hy.le))

private theorem binarySmallProjection_simplex_zero {n : ℕ}
    (σ : (TopCat.toSSet.obj E) _⦋n⦌) (j : Fin 2)
    (hσ : ∀ t, E.toSSetObjEquiv _ σ t ∈ wallComplement j) :
    (binarySmallComplementProjection E (wallComplement 0) (wallComplement 1)).f n (simplexZ σ) = 0 := by
  fin_cases j
  · have hz : (relativeChainProjection E (wallComplement 0)).f n (simplexZ σ) = 0 :=
      relativeProjection_simplex_zero _ _ hσ
    have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (binarySmallComplementLeft_projection E (wallComplement 0) (wallComplement 1)) n) (simplexZ σ)
    rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hz, map_zero] at h
    exact h.symm
  · have hz : (relativeChainProjection E (wallComplement 1)).f n (simplexZ σ) = 0 :=
      relativeProjection_simplex_zero _ _ hσ
    have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (binarySmallComplementRight_projection E (wallComplement 0) (wallComplement 1)) n) (simplexZ σ)
    rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply, hz, map_zero] at h
    exact h.symm

private theorem subdividedTriangle_boundary :
    (integralSingularChains E).d 2 1 subdividedTriangle =
      simplexZ (affinePlaneSimplex ![cornerA,cornerB]) -
      simplexZ (affinePlaneSimplex ![cornerA,edgeMidpoint]) +
      simplexZ (affinePlaneSimplex ![cornerB,cornerC]) +
      simplexZ (affinePlaneSimplex ![cornerC,edgeMidpoint]) := by
  let K := TopCat.toSSet.obj E
  have h₀ := ChainDual.simplexChain_boundary (R := ℤ) K (n := 1) firstTriangle
  have h₁ := ChainDual.simplexChain_boundary (R := ℤ) K (n := 1) secondTriangle
  rw [Fin.sum_univ_three] at h₀ h₁
  have hFace (x y z : RealPlane) (i : Fin 3) :
      K.δ i (affinePlaneSimplex ![x,y,z]) =
        (![affinePlaneSimplex ![y,z],affinePlaneSimplex ![x,z],
          affinePlaneSimplex ![x,y]] : Fin 3 → K _⦋1⦌) i := by
    rw [affinePlaneSimplex_face]
    fin_cases i <;> rfl
  simp only [firstTriangle, secondTriangle, hFace] at h₀ h₁
  change (integralSingularChains E).d 2 1 (simplexZ firstTriangle + simplexZ secondTriangle) = _
  rw [map_add]
  change (ChainDual.simplicialScalarChains (R := ℤ) K).d 2 1
    (ChainDual.simplexChain (R := ℤ) K firstTriangle) +
    (ChainDual.simplicialScalarChains (R := ℤ) K).d 2 1
      (ChainDual.simplexChain (R := ℤ) K secondTriangle) = _
  dsimp only [firstTriangle,secondTriangle]
  rw [h₀,h₁]
  dsimp only [simplexZ]
  norm_num [sub_eq_add_neg] <;> abel

/-- The subdivided integral chain is already a cycle in the small
relative chain complex used by the cup-product API. -/
theorem subdividedTriangle_small_cycle :
    (binarySmallComplementProjection E (wallComplement 0) (wallComplement 1)).f 2 subdividedTriangle ∈
      ChainRepresentatives.chainCycles (binarySmallComplementChains E (wallComplement 0) (wallComplement 1)) 2 := by
  rw [ChainRepresentatives.mem_chainCycles_iff_succ]
  let π := binarySmallComplementProjection E (wallComplement 0) (wallComplement 1)
  have h := ConcreteCategory.congr_hom (π.comm 2 1) subdividedTriangle
  simp only [ConcreteCategory.comp_apply] at h
  change (binarySmallComplementChains E (wallComplement 0) (wallComplement 1)).d 2 1
    (π.f 2 subdividedTriangle) = 0
  rw [h, subdividedTriangle_boundary, map_add, map_add, map_sub]
  have hAB := binarySmallProjection_simplex_zero (affinePlaneSimplex ![cornerA,cornerB]) 1
    (affineEdge_mem_wallComplement cornerA cornerB 1 (by norm_num [cornerA,cornerB]))
  have hAD := binarySmallProjection_simplex_zero (affinePlaneSimplex ![cornerA,edgeMidpoint]) 0
    (affineEdge_mem_wallComplement cornerA edgeMidpoint 0 (by norm_num [cornerA,edgeMidpoint]))
  have hBC := binarySmallProjection_simplex_zero (affinePlaneSimplex ![cornerB,cornerC]) 0
    (affineEdge_mem_wallComplement cornerB cornerC 0 (by norm_num [cornerB,cornerC]))
  have hCD := binarySmallProjection_simplex_zero (affinePlaneSimplex ![cornerC,edgeMidpoint]) 1
    (affineEdge_mem_wallComplement cornerC edgeMidpoint 1 (by norm_num [cornerC,edgeMidpoint]))
  simp only [π, hAB, hAD, hBC, hCD, sub_zero, add_zero]

private abbrev C := relativeSingularChains E ({0}ᶜ : Set E)
private abbrev π := relativeChainProjection E ({0}ᶜ : Set E)

private def originStandardCycle : ChainRepresentatives.chainCycles C 2 :=
  (C.sc 2).moduleCatCyclesIso.hom
    (OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalCycle ℤ 2 1)

private theorem originStandardCycle_val :
    originStandardCycle.val = π.f 2
      (simplexZ (OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardSingularSimplex 2)) := by
  let c := OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalCycle ℤ 2
  have h := ConcreteCategory.congr_hom (C.sc 2).moduleCatCyclesIso_inv_iCycles originStandardCycle
  change C.iCycles 2 ((C.sc 2).moduleCatCyclesIso.inv ((C.sc 2).moduleCatCyclesIso.hom (c 1))) =
    originStandardCycle.val at h
  rw [Iso.hom_inv_id_apply] at h
  have h' := ConcreteCategory.congr_hom
    (OAI.AlgebraicTopology.LocalHomology.FundamentalClassBoundary.Singular.standardLocalCycle_inclusion ℤ 2) 1
  exact h.symm.trans h'

private theorem originStandardCycle_class :
    ChainRepresentatives.chainClass C 2 originStandardCycle =
      OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℤ 2 := by
  rw [ChainRepresentatives.chainClass_eq_homologyπ, originStandardCycle, Iso.hom_inv_id_apply]
  rfl

private abbrev triangleChainMap : C ⟶ C := (Cohomology.relativeChainFunctor ℤ).map trianglePairMap

private def triangleCycle : ChainRepresentatives.chainCycles C 2 :=
  chainCycleMap triangleChainMap 2 originStandardCycle

private theorem triangleCycle_val : triangleCycle.val = π.f 2 (simplexZ triangle) := by
  change triangleChainMap.f 2 originStandardCycle.val = _
  rw [originStandardCycle_val]
  let s : (TopCat.toSSet.obj E) _⦋2⦌ :=
    OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardSingularSimplex 2
  let f : E ⟶ E := TopPair.Hom.fst trianglePairMap
  have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (RelativeHomotopyInvariance.TopPair.Homotopy.relativeChainProjection_naturality (R := ℤ) trianglePairMap) 2)
    (simplexZ s)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  have h' : triangleChainMap.f 2 (π.f 2 (simplexZ s)) =
      π.f 2 ((singularScalarChainMap (R := ℤ) f).f 2 (simplexZ s)) := h
  change triangleChainMap.f 2 (π.f 2 (simplexZ s)) = _
  rw [h']
  apply congrArg (π.f 2)
  have hImage : (TopCat.toSSet.map f).app _ s = triangle := triangle_is_image_of_standardSimplex
  change (simplicialScalarChainMap (R := ℤ) (TopCat.toSSet.map f)).f 2
    (ChainDual.simplexChain (R := ℤ) (TopCat.toSSet.obj E) s) = _
  rw [simplicialScalarChainMap_simplex, hImage]

def wallComparison :
    binarySmallComplementChains E (wallComplement 0) (wallComplement 1) ⟶ C :=
  binarySmallComplementToRelative E (wallComplement 0) (wallComplement 1) ≫
    OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles.relativeScalarChainsMap ℤ (𝟙 E)
      (fun x => by rw [wallComplement_union]; exact fun h => h)

private theorem wallComparison_projection :
    binarySmallComplementProjection E (wallComplement 0) (wallComplement 1) ≫ wallComparison = π := by
  unfold wallComparison
  rw [← Category.assoc, binarySmallComplementToRelative_projection,
    OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles.relativeScalarChainProjection_naturality,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- In the canonical punctured-plane pair, the small-chain representative
has the original local orientation with coefficient one. -/
theorem subdividedTriangle_represents_standardLocalClass :
    (HomologicalComplex.homologyMap wallComparison 2)
      (ChainRepresentatives.chainClass _ 2 ⟨_,subdividedTriangle_small_cycle⟩) =
      OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℤ 2 := by
  rw [chainClass_naturality]
  have hTriangle : ChainRepresentatives.chainClass C 2 triangleCycle =
      OAI.AlgebraicTopology.LocalHomology.FundamentalClass.Singular.standardLocalClass ℤ 2 := by
    rw [triangleCycle, ← chainClass_naturality, originStandardCycle_class]
    exact trianglePairMap_preserves_standardLocalClass ℤ
  rw [← hTriangle, ChainRepresentatives.chainClass_eq_iff_exists]
  refine ⟨π.f 3 (simplexZ subdivisionTetrahedron),?_⟩
  rw [← subdividedTriangle_relative_difference, map_sub, triangleCycle_val]
  have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom wallComparison_projection 2)
    subdividedTriangle
  exact congrArg (· - π.f 2 (simplexZ triangle)) h.symm

#print axioms triangle_is_image_of_standardSimplex
#print axioms subdividedTriangle_relative_difference
#print axioms subdividedTriangle_small_cycle
#print axioms subdividedTriangle_represents_standardLocalClass

end

end MumfordUpstream.TransverseSquareOrientation
