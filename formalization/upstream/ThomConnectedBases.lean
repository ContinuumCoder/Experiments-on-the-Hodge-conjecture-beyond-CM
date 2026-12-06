import MumfordUpstream.NativeThomLeray
import Mumford.ThomOpenBases
import Mumford.LerayShiftTruncation

/-! # Connected punctured neighborhoods in the geometric normal charts -/

namespace MumfordUpstream.ThomConnectedBases

open CategoryTheory TopologicalSpace Set Metric
open Mumford.ThomOpenBases Mumford.CurveConstantExtension
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open Mumford.CurveLerayShift MumfordUpstream.NativeThomLeray
open Mumford.LerayShiftTruncation Mumford.RationalLerayEdgeNaturality
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private theorem pathConnected_preimage_openInclusion {X : TopCat.{0}} (U W : Opens X)
    (h : IsPathConnected ((W : Set X) ∩ (U : Set X))) :
    PathConnectedSpace ((Opens.map U.inclusion').obj W) := by
  let K : Set U := Subtype.val ⁻¹' (W : Set X)
  change PathConnectedSpace K
  apply (isPathConnected_iff_pathConnectedSpace (F := K)).mp
  have h' := h.preimage_coe (U := (U : Set X)) inter_subset_right
  have he : (Subtype.val ⁻¹' ((W : Set X) ∩ (U : Set X)) : Set U) = K := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property⟩⟩
  exact he ▸ h'

private theorem normalChartConnected {M : Type} [TopologicalSpace M] {X : Type} [TopologicalSpace X]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : M → X} {z : M} (P : ImmersionNormalPair E F i z)
    (hF : 1 < Module.rank ℝ F) (V : Opens X) (hzV : i z ∈ V) :
    ∃ W : Opens X, i z ∈ W ∧ W ≤ V ∧ IsPathConnected (W : Set X) ∧
      IsPathConnected ((W : Set X) ∩ (Set.range i)ᶜ) := by
  let c := P.ambientChart
  let K : Set X := (V : Set X) ∩ c.source
  have hK : IsOpen (c '' K) := c.isOpen_image_of_subset_source (V.isOpen.inter c.open_source) inter_subset_right
  have hzK : (0 : E × F) ∈ c '' K := ⟨i z, ⟨hzV, P.point_mem_source⟩, P.point_coordinates⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hK (0 : E × F) hzK
  let r := min ε P.radius
  have hr : 0 < r := lt_min hε P.radius_pos
  let B : Set (E × F) := ball (0 : E) r ×ˢ ball (0 : F) r
  have hBopen : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hBsmall : B ⊆ c '' K := by
    intro q hq
    apply hεsub
    change dist q (0, 0) < ε
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le hq.1 (min_le_left _ _), lt_of_lt_of_le hq.2 (min_le_left _ _)⟩
  have hBbig : B ⊆ (ball (0 : E) P.radius ×ˢ ball (0 : F) P.radius) :=
    Set.prod_mono (ball_subset_ball (min_le_right _ _)) (ball_subset_ball (min_le_right _ _))
  have hB : B ⊆ c.symm.source := fun q hq => P.product_subset_target (hBbig hq)
  let W : Opens X := ⟨c.symm '' B, c.symm.isOpen_image_of_subset_source hBopen hB⟩
  have hzW : i z ∈ W := ⟨(0, 0), ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩, by
    rw [← P.point_coordinates, P.ambientChart.left_inv P.point_mem_source]⟩
  have hWV : W ≤ V := by
    rintro y ⟨q, hq, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hBsmall hq
    rw [c.left_inv hx.2]
    exact hx.1
  have hW : IsPathConnected (W : Set X) :=
    ((isPathConnected_ball hr).prod (isPathConnected_ball hr)).image' (c.symm.continuousOn.mono hB)
  let B0 : Set (E × F) := ball (0 : E) r ×ˢ (ball (0 : F) r \ {0})
  have hB0 : B0 ⊆ B := Set.prod_mono le_rfl Set.sdiff_subset
  have hnorm (q : E × F) (hq : q ∈ B) : c.symm q ∈ Set.range i ↔ q.2 = 0 := by
    have h := P.range_iff (c.symm q) ⟨q, hBbig hq, rfl⟩
    change c.symm q ∈ Set.range i ↔ (c (c.symm q)).2 = 0 at h
    rwa [c.right_inv (hB hq)] at h
  have himage : c.symm '' B0 = (W : Set X) ∩ (Set.range i)ᶜ := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨q, hB0 hq, rfl⟩, ?_⟩
      intro hi
      exact hq.2.2 ((hnorm q (hB0 hq)).1 hi)
    · rintro ⟨⟨q, hq, rfl⟩, hy⟩
      refine ⟨q, ⟨hq.1, hq.2, ?_⟩, rfl⟩
      intro h0
      exact hy ((hnorm q hq).2 h0)
  refine ⟨W, hzW, hWV, hW, ?_⟩
  rw [← himage]
  exact ((isPathConnected_ball hr).prod (puncturedBall_isPathConnected hF hr)).image'
    (c.symm.continuousOn.mono (hB0.trans hB))

private theorem complexPi_realRank_gt_one (p : ℕ) (hp : 0 < p) : 1 < Module.rank ℝ (Fin p → ℂ) := by
  have h : Module.finrank ℝ (Fin p → ℂ) = p * 2 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show 1 < Module.finrank ℝ (Fin p → ℂ) by omega)

variable {A : Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety} {p : ℕ}

private abbrev geometricOpenInclusion (Z : DimensionCycles.DimensionCycleSupport A p) :=
  @Opens.inclusion' (TopCat.of Z.regularAmbientSpace) Z.regularThomComplementOpen

/-- The connected punctured neighborhoods are supplied by actual
complex normal coordinate charts on the regular locus. -/
theorem geometric_hasConnectedPreimageBasis (Z : DimensionCycles.DimensionCycleSupport A p) (hp : 0 < p) :
    HasConnectedPreimageBasis (geometricOpenInclusion Z) := by
  let X := TopCat.of Z.regularAmbientSpace
  let U : Opens X := Z.regularThomComplementOpen
  let i := Z.regularComplementInclusion
  intro x V hxV
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨W, hzW, hWV, hW, hU⟩ := normalChartConnected (Z.regularFixedNormalPair z)
      (complexPi_realRank_gt_one p hp) V hxV
    have hpre : PathConnectedSpace ((Opens.map U.inclusion').obj W) := pathConnected_preimage_openInclusion U W hU
    let : PathConnectedSpace W := isPathConnected_iff_pathConnectedSpace.mp hW
    exact ⟨W, hzW, hWV, inferInstance, inferInstance, inferInstance⟩
  · have hxU : x ∈ U := hx
    obtain ⟨W, hxW, hW, hsub⟩ := charted_contractibleOpenBasis (E := A.analyticModel) x (V ⊓ U) ⟨hxV, hxU⟩
    let : ContractibleSpace W := hW
    have hWP : IsPathConnected (W : Set X) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    have hWU : (W : Set X) ∩ (U : Set X) = (W : Set X) := Set.inter_eq_left.mpr (hsub.trans inf_le_right)
    have hpre : PathConnectedSpace ((Opens.map U.inclusion').obj W) := pathConnected_preimage_openInclusion U W
      (hWU.symm ▸ hWP)
    exact ⟨W, hxW, hsub.trans inf_le_left, inferInstance, inferInstance, inferInstance⟩

/-- The regular geometric Thom orientation with both local topology
requirements discharged by the charted manifold and its complex normal charts. -/
def geometricOrientation (Z : DimensionCycles.DimensionCycleSupport A p) (hp : 0 < p) :
    ((derivedRationalPushforward Z.regularComplementTopCatMap).obj
      (constantRationalComplex (TopCat.of Z.regularAnalyticSpace)))⟦-((2 * p : ℕ) : ℤ)⟧ ≅
      rationalSupportSheafComplex (geometricOpenInclusion Z) :=
  geometricNativeDerivedOrientation Z hp (charted_contractibleOpenBasis (E := A.analyticModel))
    (geometric_hasConnectedPreimageBasis Z hp)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

/-- The native Gysin map on the base defined by the geometric Thom
orientation and the map which forgets support. -/
def geometricGysinMap (Z : DimensionCycles.DimensionCycleSupport A p) (hp : 0 < p)
    {S : TopCat.{0}} (f : TopCat.of Z.regularAmbientSpace ⟶ S) :
    (directImageConstant (Z.regularComplementTopCatMap ≫ f))⟦-((2 * p : ℕ) : ℤ)⟧ ⟶ directImageConstant f :=
  supportedDirectImageMap Z.regularComplementTopCatMap f (geometricOpenInclusion Z) (2 * p : ℕ)
    (geometricOrientation Z hp)

/-- The native geometric Gysin map of the actual regular immersion
preserves the first Leray filtration step in the shifted degree. -/
theorem geometricGysin_firstLeray (Z : DimensionCycles.DimensionCycleSupport A p) (hp : 0 < p)
    {S : TopCat.{0}} (f : TopCat.of Z.regularAmbientSpace ⟶ S) (n : ℤ) :
    let r : ℤ := (2 * p : ℕ)
    let K := directImageConstant (Z.regularComplementTopCatMap ≫ f)
    let L := directImageConstant f
    let u := geometricGysinMap Z hp f
    firstStepInclusion K n ≫ shiftedCohomologyMap r n u =
      shiftedFirstStepMap r n u ≫ firstStepInclusion L (n + r) :=
  firstStep_supportedDirectImageMap Z.regularComplementTopCatMap f (geometricOpenInclusion Z)
    (2 * p : ℕ) n (geometricOrientation Z hp)

/-- The regular-locus Gysin map acts on the first Leray term by ordinary
degree-one cohomology of the actual shifted higher-direct-image map. -/
theorem geometricGysin_firstLeray_degreeOne (Z : DimensionCycles.DimensionCycleSupport A p) (hp : 0 < p)
    {S : TopCat.{0}} (f : TopCat.of Z.regularAmbientSpace ⟶ S) (q : ℤ) :
    let a : ℤ := -((2 * p : ℕ) : ℤ)
    let k : ℤ := q + ((2 * p : ℕ) : ℤ)
    let h : a + (k + 1) = q + 1 := by dsimp [a, k]; omega
    let K := directImageConstant (Z.regularComplementTopCatMap ≫ f)
    let L := directImageConstant f
    let u := geometricGysinMap Z hp f
    let T := DerivedCategory.Plus.TStructure.t (C := RationalSheaves S)
    (firstStepShiftIso K a (q + 1) (k + 1) h).hom ≫
      (rationalHypercohomology S (k + 1)).map ((T.truncLT (k + 1)).map u) ≫
        (firstStepToDegreeOne S k).app L =
      shiftedSourceFirstStepToDegreeOne K a q k h ≫ shiftedDegreeOneMap a q k h u :=
  shiftedFirstStepToDegreeOne_natural _ _ _ (by omega) (geometricGysinMap Z hp f)

#print axioms geometric_hasConnectedPreimageBasis
#print axioms geometricOrientation
#print axioms geometricGysin_firstLeray
#print axioms geometricGysin_firstLeray_degreeOne

end

end MumfordUpstream.ThomConnectedBases
