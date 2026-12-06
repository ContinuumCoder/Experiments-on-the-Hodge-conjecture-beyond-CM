import MumfordUpstream.CubicMarkedCompactTube
import MumfordUpstream.CubicRegularAmbientCoordinates
import MumfordUpstream.NewtonHorizontalTangent
import MumfordUpstream.PrescribedTangentPartition

/-! A horizontal tangent field on a compact disk of the actual cubic
family, with its prescribed Newton form near each marked section. -/

namespace MumfordUpstream.CubicAmbientTopology

open Function Set Metric
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAnalyticJets MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.CubicAmbientSeparation
open scoped Manifold ContDiff

noncomputable section

abbrev cubicRealModel := (𝓘(ℝ,ℂ)).prod 𝓘(ℝ,AmbientModel)
private abbrev M := ℂ × CompactAmbient

def cubicNormalCoordinate {ι : Type*} [Fintype ι] (i : ι) : ℂ × (ι → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).comp
    (ContinuousLinearMap.snd ℝ ℂ (ι → ℂ))

def cubicNormalAxis {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : ℂ →L[ℝ] ℂ × (ι → ℂ) :=
  (0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.pi
    (fun j => if j = i then ContinuousLinearMap.id ℝ ℂ else 0))

theorem cubicNormalCoordinate_axis {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (t : ℂ) :
    cubicNormalCoordinate i (cubicNormalAxis i t) = t := by
  simp [cubicNormalCoordinate,cubicNormalAxis]

def CubicNewtonPatch.horizontalField {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) (θ : ℂ) (y : M) : TangentSpace cubicRealModel y :=
  chartVectorFieldPushforward P.chart
    (fun z => (θ,relativeNewtonHorizontalFibreVector P.equation θ z)) y

theorem CubicNewtonPatch.normal_ne_zero_of_regular {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) (y : cubicWitnessAmbientSet q S)
    (hY : y.val ∈ P.outer) (hReg : cubicWitnessMark q y = none) :
    (P.chart.symm y.val).2 ≠ 0 := by
  obtain ⟨z,hz,hzy⟩ := hY
  have hzS := P.closedBall_source (ball_subset_closedBall hz)
  have hEq : P.chart.symm y.val = z := by rw [← hzy,P.chart.left_inv hzS]
  rw [hEq]
  intro hn
  let t : S := ⟨z.1,(P.chart_base z hzS).1⟩
  have he : z = (t.val,0) := Prod.ext rfl hn
  have hCenter : y.val = (t.val,sectionPoint q t j) :=
    hzy.symm.trans (he ▸ P.chart_section t (he ▸ hzS))
  have ht : cubicWitnessAmbientBase y = t := Subtype.ext (congrArg Prod.fst hCenter)
  apply (cubicWitnessMark_eq_none y).mp hReg
  exact ⟨j,ht ▸ (congrArg Prod.snd hCenter).symm⟩

theorem CubicNewtonPatch.horizontalField_smooth {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) (θ : ℂ) (y : cubicWitnessAmbientSet q S)
    (hy : y.val ∈ P.outer) (hReg : cubicWitnessMark q y = none) :
    ContMDiffAt cubicRealModel cubicRealModel.tangent 1
      (fun x => (⟨x,P.horizontalField θ x⟩ : TangentBundle cubicRealModel M)) y.val := by
  have hN := P.normal_ne_zero_of_regular y hy hReg
  obtain ⟨z,hz,hzy⟩ := hy
  have hzS := P.closedBall_source (ball_subset_closedBall hz)
  have hEq : P.chart.symm y.val = z := by rw [← hzy,P.chart.left_inv hzS]
  have hT : y.val ∈ P.chart.target := hzy ▸ P.chart.map_source hzS
  apply chartVectorFieldPushforward_contMDiffAt _ _ hT P.chart_smooth
    (((P.inverse_smooth _ hT).contMDiffAt (P.chart.open_target.mem_nhds hT)).of_le (by decide))
  rw [hEq] at hN ⊢
  exact contDiffAt_const.prodMk (relativeNewtonHorizontalFibreVector_contDiffAt _
    θ _ (P.gradient z hz hN))

theorem CubicNewtonPatch.horizontalField_tangent {q : CubicBranchParameter} {S : Set ℂ} {s : S} {j : Fin 2}
    (P : CubicNewtonPatch q S s j) (θ : ℂ) (y : cubicWitnessAmbientSet q S)
    (hy : y.val ∈ P.outer) (hReg : cubicWitnessMark q y = none) :
    P.horizontalField θ y.val ∈ tangentOfVanishingIdeal (I := cubicRealModel) (cubicWitnessAmbientSet q S) y.val ∧
      mfderiv cubicRealModel 𝓘(ℝ,ℂ) Prod.fst y.val (P.horizontalField θ y.val) = θ := by
  have hN := P.normal_ne_zero_of_regular y hy hReg
  obtain ⟨z,hz,hzy⟩ := hy
  have hEq : P.chart.symm y.val = z := by rw [← hzy,P.chart.left_inv (P.closedBall_source (ball_subset_closedBall hz))]
  rw [hEq] at hN
  have hc := newtonChartHorizontalTangent P.equation P.chart (cubicWitnessAmbientSet q S) Prod.fst θ
    (W := ball (s.val,0) P.radius) isOpen_ball (ball_subset_closedBall.trans P.closedBall_source) P.gradient
    (P.chart_smooth.of_le (by decide)) hz hN (hzy.symm ▸ y.property) (contMDiffAt_fst.mdifferentiableAt one_ne_zero)
    (fun t ht => (P.chart_base t ht).2) P.chart_equation
  exact hzy ▸ hc

set_option maxHeartbeats 5600000 in
theorem exists_cubicHorizontalField {S : Set ℂ} (hS : IsOpen S) (q : CubicBranchParameter) (s : S)
    (hGood : ∀ t ∈ S, let b := branchLineFromWitness q t
      Function.Injective b.points ∧ b.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients b.rows b.gamma) = range (movingSectionAmbientPoint b.rows b.gamma))
    (D : CubicMarkedCompactTube q S s) (θ : ℂ)
    (hp : IsProperMap (cubicWitnessAmbientBase (q := q) (S := S))) :
    ∃ v : (x : M) → TangentSpace cubicRealModel x,
      (∀ y : cubicWitnessAmbientSet q S, cubicWitnessMark q y = none →
        ContMDiffAt cubicRealModel cubicRealModel.tangent 1
          (fun x => (⟨x,v x⟩ : TangentBundle cubicRealModel M)) y.val) ∧
      (∀ y : cubicWitnessAmbientSet q S, y.val.1 ∈ closedBall s.val D.radius →
        cubicWitnessMark q y = none →
        v y.val ∈ tangentOfVanishingIdeal (I := cubicRealModel) (cubicWitnessAmbientSet q S) y.val ∧
          mfderiv cubicRealModel 𝓘(ℝ,ℂ) Prod.fst y.val (v y.val) = θ) ∧
      ∀ j (y : M), y ∈ (D.patch j).inner → y ∈ cubicAmbientDisk q s D.radius →
        v y = (D.patch j).horizontalField θ y := by
  classical
  letI : T2Space CompactAmbient := compactAmbient_t2Space
  letI : CompactSpace CompactAmbient := compactAmbient_compactSpace
  let Y := cubicWitnessAmbientSet q S
  let K := cubicAmbientDisk q s D.radius
  let R : Set M := {y | ∃ h : y ∈ Y, cubicWitnessMark q ⟨y,h⟩ = none}
  let horiz : (x : M) → Set (TangentSpace cubicRealModel x) := fun y =>
    if y ∈ R then {v | mfderiv cubicRealModel 𝓘(ℝ,ℂ) Prod.fst y v = θ} ∩
      (tangentOfVanishingIdeal (I := cubicRealModel) Y y : Set (TangentSpace cubicRealModel y))
    else univ
  have hK : IsClosed K := (cubicAmbientDisk_compact q s D.radius D.disk_base hp).isClosed
  have hConv (x : M) (_ : x ∈ K) : Convex ℝ (horiz x) := by
    by_cases h : x ∈ R
    · simpa only [horiz,ite_eq_left h] using convex_horizontalVanishingTangent (I := cubicRealModel) Y x Prod.fst θ
    · simp [horiz,h,convex_univ]
  have hLocal : ∀ x ∈ K \ (⋃ j, (D.patch j).inner), ∃ (U : Set M) (_ : IsOpen U) (_ : x ∈ U)
      (w : (x : M) → TangentSpace cubicRealModel x),
        (∀ y ∈ U, y ∈ R → ContMDiffAt cubicRealModel cubicRealModel.tangent 1
          (fun z => (⟨z,w z⟩ : TangentBundle cubicRealModel M)) y) ∧
        ∀ y ∈ U, y ∈ K → w y ∈ horiz y := by
    intro x hx
    let y : Y := ⟨x,hx.1.1⟩
    have hR := D.regular_outside_inner y hx.1.2 hx.2
    obtain ⟨ι,hι,i,c,hc,hcs,hci,hEq⟩ := exists_cubicRegularAmbientCoordinates hS q hGood y hR
    let w (z : M) := chartVectorFieldPushforward (I := cubicRealModel) c (fun _ => (θ,0)) z
    refine ⟨c.target,c.open_target,hc,w,?_,?_⟩
    · intro z hz _
      exact chartVectorFieldPushforward_contMDiffAt _ _ hz hcs
        (((hci _ hz).contMDiffAt (c.open_target.mem_nhds hz)).of_le (by decide)) contDiffAt_const
    · intro z hz hKz
      by_cases hRz : z ∈ R
      · rw [show horiz z = _ from ite_eq_left hRz]
        let p := c.symm z
        have hp := c.map_target hz
        have he : c p = z := c.right_inv hz
        have hg := regularChartHorizontalTangent c Y Prod.fst (ContinuousLinearMap.fst ℝ ℂ (ι → ℂ))
          (cubicNormalCoordinate i) θ (θ,0) (by simp [cubicNormalCoordinate]) rfl hp
          (he.symm ▸ hKz.1) (hcs.of_le (by decide)) (contMDiffAt_fst.mdifferentiableAt one_ne_zero)
          (fun v hv => (hEq v hv).1) (fun v hv => (hEq v hv).2)
        exact he ▸ ⟨hg.2,hg.1⟩
      · rw [show horiz z = univ from ite_eq_right hRz]
        exact mem_univ _
  obtain ⟨v,hSmooth,hHoriz,hAgree⟩ :=
    exists_partiallySmoothTangentSection_prescribed K hK R horiz hConv
      (fun j => (D.patch j).outer) (fun j => (D.patch j).inner)
      (fun j => (D.patch j).open_outer) D.disjoint_outer (fun j => (D.patch j).compact_inner.isClosed)
      (fun j => (D.patch j).inner_subset_outer) (fun j => (D.patch j).horizontalField θ)
      (fun j y hy hR => by
        obtain ⟨hyY,hyR⟩ := hR
        exact (D.patch j).horizontalField_smooth θ ⟨y,hyY⟩ hy hyR)
      (fun j y hy hK => by
        by_cases hR : y ∈ R
        · obtain ⟨hyY,hyR⟩ := hR
          have hg := (D.patch j).horizontalField_tangent θ ⟨y,hyY⟩ hy hyR
          rw [show horiz y = _ from ite_eq_left (show y ∈ R from ⟨hyY,hyR⟩)]
          exact ⟨hg.2,hg.1⟩
        · rw [show horiz y = univ from ite_eq_right hR]
          exact mem_univ _) hLocal
  refine ⟨v,fun y hy => hSmooth _ ⟨y.property,hy⟩,?_,hAgree⟩
  intro y hy hR
  have h := hHoriz y.val ⟨y.property,hy⟩
  rw [show horiz y.val = _ from ite_eq_left (show y.val ∈ R from ⟨y.property,hR⟩)] at h
  exact ⟨h.2,h.1⟩

#print axioms exists_cubicHorizontalField

end
end MumfordUpstream.CubicAmbientTopology
