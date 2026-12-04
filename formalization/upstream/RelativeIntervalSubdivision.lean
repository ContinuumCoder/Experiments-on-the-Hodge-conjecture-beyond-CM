import MumfordUpstream.CyclicPeriodIntervalSubdivision
import MumfordUpstream.StandardTransverseCrossingCup
import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains

/-! Subdivision computes the projection of an actual lifted interval
cycle to the transverse relative pair. All pieces outside the cut
vanish in the relative singular complex. -/

namespace MumfordUpstream

open CategoryTheory Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

/-- A path entirely in the complementary subspace projects to zero
already on the actual relative chains. -/
theorem relativePeriodEdge_eq_zero {X : TopCat} {A : Set X} (p : TopCat.I ⟶ X)
    (h : ∀ t : TopCat.I, p t ∈ A) :
    (relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) p) = 0 := by
  let j : TopCat.of A ⟶ X := subspaceInclusion X A
  let pA : TopCat.I ⟶ TopCat.of A := TopCat.ofHom ⟨fun t => ⟨p t,h t⟩,
    p.hom.continuous.subtype_mk _⟩
  have hj : pA ≫ j = p := rfl
  let z := periodEdge (R := ℚ) pA
  have hZ := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (scalarSubspaceChainInclusion_projection ℚ X A) 1) z
  change (((singularScalarChainMap (R := ℚ) j).f 1 ≫
      (relativeScalarChainProjection ℚ X A).f 1).hom z) =
    (0 : (Evaluation.singularScalarChains (R := ℚ) (TopCat.of A)).X 1 ⟶
      (relativeScalarChains ℚ X A).X 1).hom z at hZ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hZ
  rwa [show z = periodEdge (R := ℚ) pA from rfl, periodEdge_pushforward, hj] at hZ

/-- An affine subpath stays between its two ordered time endpoints. -/
theorem affineTimePath_between (x y : unitInterval) (hxy : x ≤ y) (s : TopCat.I) :
    x ≤ (affineTimePath x y s).down ∧ (affineTimePath x y s).down ≤ y := by
  change x.val ≤ (y.val-x.val)*s.down.val + x.val ∧ (y.val-x.val)*s.down.val + x.val ≤ y.val
  have h₀ : 0 ≤ y.val - x.val := sub_nonneg.mpr hxy
  exact ⟨le_add_of_nonneg_left (mul_nonneg h₀ s.down.property.1), by
    have h := mul_le_mul_of_nonneg_left s.down.property.2 h₀
    linarith⟩

/-- The time partition with two internal endpoints. -/
def threeIntervalCuts (x y : unitInterval) (j : ℕ) : unitInterval :=
  if j = 0 then 0 else if j = 1 then x else if j = 2 then y else 1

theorem threeIntervalCuts_monotone (x y : unitInterval) (hxy : x ≤ y) :
    Monotone (threeIntervalCuts x y) := by
  intro i j hij
  unfold threeIntervalCuts
  split_ifs <;> first | exact bot_le | exact le_top | exact hxy | exact le_rfl | omega

/-- The endpoint values of an affine subpath are its chosen times. -/
theorem affineTimePath_endpoint (x y : unitInterval) :
    affineTimePath.{0} x y 0 = ULift.up x ∧ affineTimePath.{0} x y 1 = ULift.up y := by
  constructor <;> apply ULift.ext <;> apply Subtype.ext
  · change (y.val-x.val)*0 + x.val = x.val
    simp
  · change (y.val-x.val)*1 + x.val = y.val
    ring

/-- Subdivision of a path in a relative pair retains only the selected
edge when every other piece is contained in the complementary space. -/
theorem relativePathClass_eq_selected_edge
    {X : TopCat} (A : Set X) (a : TopCat.I ⟶ X)
    (h₀ : a 0 ∈ A) (h₁ : a 1 ∈ A)
    (t : ℕ → unitInterval) (n k : ℕ) (hk : k < n+1)
    (ht₀ : t 0 = 0) (ht₁ : t (n+1) = 1) (ht : Monotone t)
    (hOther : ∀ j < n+1, j ≠ k → ∀ s : TopCat.I, (affineTimePath (t j) (t (j+1)) ≫ a) s ∈ A)
    (hk₀ : (affineTimePath (t k) (t (k+1)) ≫ a) 0 ∈ A)
    (hk₁ : (affineTimePath (t k) (t (k+1)) ≫ a) 1 ∈ A) :
    ChainRepresentatives.chainClass _ 1 (relativePathCycle a h₀ h₁) =
      ChainRepresentatives.chainClass _ 1
        (relativePathCycle (affineTimePath (t k) (t (k+1)) ≫ a) hk₀ hk₁) := by
  let B := relativeScalarChains ℚ X A
  let π := relativeScalarChainProjection ℚ X A
  let p (j : ℕ) := affineTimePath (t j) (t (j+1)) ≫ a
  obtain ⟨z,hz⟩ := singularPathEdge_finite_subdivide (R := ℚ) a t n ht₀ ht₁ ht
  change (Evaluation.singularScalarChains (R := ℚ) X).d 2 1 z =
    (∑ j ∈ Finset.range (n+1), periodEdge (R := ℚ) (p j)) - periodEdge (R := ℚ) a at hz
  have hπ := ConcreteCategory.congr_hom (π.comm 2 1) z
  simp only [ConcreteCategory.comp_apply] at hπ
  have hsum : ∑ j ∈ Finset.range (n+1), π.f 1 (periodEdge (R := ℚ) (p j)) =
      π.f 1 (periodEdge (R := ℚ) (p k)) := by
    apply Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)
    intro j hj hne
    exact relativePeriodEdge_eq_zero (p j) (hOther j (Finset.mem_range.mp hj) hne)
  apply (ChainRepresentatives.chainClass_eq_iff_exists B 1 _ _).mpr
  refine ⟨-(π.f 2 z),?_⟩
  change B.d 2 1 (-(π.f 2 z)) = π.f 1 (periodEdge (R := ℚ) a) -
    π.f 1 (periodEdge (R := ℚ) (p k))
  rw [map_neg,hπ,hz,map_sub,map_sum,hsum]
  abel

theorem relativePathClass_eq_middle_edge
    {X : TopCat} (A : Set X) (p : TopCat.I ⟶ X)
    (h₀ : p 0 ∈ A) (h₁ : p 1 ∈ A) (a b : unitInterval) (hab : a ≤ b)
    (hEarly : ∀ s : TopCat.I, (affineTimePath 0 a ≫ p) s ∈ A)
    (hLate : ∀ s : TopCat.I, (affineTimePath b 1 ≫ p) s ∈ A)
    (hk₀ : (affineTimePath a b ≫ p) 0 ∈ A)
    (hk₁ : (affineTimePath a b ≫ p) 1 ∈ A) :
    ChainRepresentatives.chainClass _ 1 (relativePathCycle p h₀ h₁) =
      ChainRepresentatives.chainClass _ 1 (relativePathCycle (affineTimePath a b ≫ p) hk₀ hk₁) := by
  let times := threeIntervalCuts a b
  have hP₀ : (affineTimePath (times 1) (times 2) ≫ p) 0 ∈ A := by
    simpa [times,threeIntervalCuts] using hk₀
  have hP₁ : (affineTimePath (times 1) (times 2) ≫ p) 1 ∈ A := by
    simpa [times,threeIntervalCuts] using hk₁
  have h := relativePathClass_eq_selected_edge A p h₀ h₁ times 2 1
    (by decide) (by simp [times,threeIntervalCuts]) (by simp [times,threeIntervalCuts])
    (threeIntervalCuts_monotone a b hab) ?_ hP₀ hP₁
  · simpa [times,threeIntervalCuts] using h
  · intro j hj hne s
    have hJ : j = 0 ∨ j = 2 := by omega
    rcases hJ with rfl | rfl
    · simpa [times,threeIntervalCuts] using hEarly s
    · simpa [times,threeIntervalCuts] using hLate s

/-- If a subdivision has one edge in a transverse cut, projection of the
closed difference class retains precisely that edge with its original sign. -/
theorem relativeProjection_periodPathsDifference_eq_selected_edge
    {X : TopCat} (A : Set X) (a c : TopCat.I ⟶ X)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1)
    (t : ℕ → unitInterval) (n k : ℕ) (hk : k < n+1)
    (ht₀ : t 0 = 0) (ht₁ : t (n+1) = 1) (ht : Monotone t)
    (hD : ∀ s : TopCat.I, c s ∈ A)
    (hOther : ∀ j < n+1, j ≠ k → ∀ s : TopCat.I, (affineTimePath (t j) (t (j+1)) ≫ a) s ∈ A)
    (hk₀ : (affineTimePath (t k) (t (k+1)) ≫ a) 0 ∈ A)
    (hk₁ : (affineTimePath (t k) (t (k+1)) ≫ a) 1 ∈ A) :
    HomologicalComplex.homologyMap (relativeScalarChainProjection ℚ X A) 1
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁)) =
    -ChainRepresentatives.chainClass _ 1
      (relativePathCycle (affineTimePath (t k) (t (k+1)) ≫ a) hk₀ hk₁) := by
  let B := relativeScalarChains ℚ X A
  let π := relativeScalarChainProjection ℚ X A
  let p (j : ℕ) := affineTimePath (t j) (t (j+1)) ≫ a
  let u := periodPathsDifference (R := ℚ) a c h₀ h₁
  let v := relativePathCycle (p k) hk₀ hk₁
  obtain ⟨z,hz⟩ := singularPathEdge_finite_subdivide (R := ℚ) a t n ht₀ ht₁ ht
  change (Evaluation.singularScalarChains (R := ℚ) X).d 2 1 z =
    (∑ j ∈ Finset.range (n+1), periodEdge (R := ℚ) (p j)) - periodEdge (R := ℚ) a at hz
  have hπ := ConcreteCategory.congr_hom (π.comm 2 1) z
  simp only [ConcreteCategory.comp_apply] at hπ
  have hDiff : (π.f 1) (periodEdge (R := ℚ) c) = 0 := relativePeriodEdge_eq_zero c hD
  have hsum : ∑ j ∈ Finset.range (n+1), π.f 1 (periodEdge (R := ℚ) (p j)) =
      π.f 1 (periodEdge (R := ℚ) (p k)) := by
    apply Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)
    intro j hj hne
    exact relativePeriodEdge_eq_zero (p j) (hOther j (Finset.mem_range.mp hj) hne)
  change HomologicalComplex.homologyMap π 1 (ChainRepresentatives.chainClass _ 1 u) =
    -ChainRepresentatives.chainClass _ 1 v
  rw [chainClass_naturality π 1 u, ← map_neg]
  apply (ChainRepresentatives.chainClass_eq_iff_exists B 1 _ _).mpr
  refine ⟨π.f 2 z, ?_⟩
  change B.d 2 1 (π.f 2 z) =
    π.f 1 (periodEdge (R := ℚ) c - periodEdge (R := ℚ) a) -
    -(π.f 1 (periodEdge (R := ℚ) (p k)))
  rw [hπ,hz,map_sub,map_sum,hsum,map_sub,hDiff,zero_sub]
  abel

/-- Moving the clipped open edge into the global transverse pair sends
its actual relative class to the class of the same path. -/
theorem relativePathClass_map
    {X Y : TopCat} {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (p : TopCat.I ⟶ X) (h₀ : p 0 ∈ A) (h₁ : p 1 ∈ A) :
    HomologicalComplex.homologyMap (relativeScalarChainsMap ℚ f hf) 1
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle p h₀ h₁)) =
    ChainRepresentatives.chainClass _ 1 (relativePathCycle (p ≫ f) (hf h₀) (hf h₁)) := by
  rw [chainClass_naturality (relativeScalarChainsMap ℚ f hf) 1]
  apply congrArg (ChainRepresentatives.chainClass _ 1)
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (relativeScalarChainProjection_naturality ℚ f hf) 1)
    (periodEdge (R := ℚ) p)
  change ((((relativeScalarChainProjection ℚ X A).f 1 ≫
    (relativeScalarChainsMap ℚ f hf).f 1).hom) (periodEdge (R := ℚ) p)) =
    (((singularScalarChainMap (R := ℚ) f).f 1 ≫ (relativeScalarChainProjection ℚ Y B).f 1).hom)
      (periodEdge (R := ℚ) p) at h
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply] at h
  rw [show ((singularScalarChainMap (R := ℚ) f).f 1).hom (periodEdge (R := ℚ) p) =
    periodEdge (R := ℚ) (p ≫ f) from periodEdge_pushforward p f] at h
  exact h

#print axioms relativePeriodEdge_eq_zero
#print axioms relativePathClass_eq_selected_edge
#print axioms relativePathClass_eq_middle_edge
#print axioms relativeProjection_periodPathsDifference_eq_selected_edge
#print axioms relativePathClass_map

end

end MumfordUpstream
