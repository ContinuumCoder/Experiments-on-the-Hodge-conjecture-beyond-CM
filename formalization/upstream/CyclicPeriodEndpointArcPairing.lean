import MumfordUpstream.SignedEndpointIntervalIntersection
import MumfordUpstream.CyclicPeriodNativeIntervalIntersection
import MumfordUpstream.CyclicPeriodArcAvoidance

/-! Branch-disk cuts give the signed endpoint intersection of two
actual compact cyclic-cover interval differences. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

structure NativePeriodEndArc {X : TopCat.{0}} (l k : TopCat.I ⟶ X) where
  r : ℝ
  radius_pos : 0 < r
  u : C(ball (0 : ℂ) r,X)
  t : TopCat.I
  time_pos : 0 < t.down.val
  time_lt_half : t.down.val < 1/2
  g : TopCat.I ⟶ TopCat.of (ball (0 : ℂ) r)
  lCut : TopCat.I ⟶ TopCat.of (ball (0 : ℂ) r)
  kCut : TopCat.I ⟶ TopCat.of (ball (0 : ℂ) r)
  left_cut : affineTimePath 0 t.down ≫ l = lCut ≫ TopCat.ofHom u
  right_cut : affineTimePath 0 t.down ≫ k = kCut ≫ TopCat.ofHom u
  common_start : lCut 0 = kCut 0
  arc_start : g 0 = lCut 1
  arc_end : g 1 = kCut 1

abbrev NativePeriodEndArc.arc {X : TopCat.{0}} {l k : TopCat.I ⟶ X}
    (A : NativePeriodEndArc l k) : TopCat.I ⟶ X := A.g ≫ TopCat.ofHom A.u

theorem exists_nativePeriodEndArc_of_circle
    {X : TopCat.{0}} {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r,X)) (hu : IsOpenEmbedding u)
    (l k : TopCat.I ⟶ X) (h₀ : k 0 = l 0)
    (t : TopCat.I) (ht : 0 < t.down.val) (ht' : t.down.val < 1/2)
    (hL : ∀ w : TopCat.I, w.down.val ≤ t.down.val → l w ∈ range u)
    (hK : ∀ w : TopCat.I, w.down.val ≤ t.down.val → k w ∈ range u)
    (q : ℂ) (hq : ‖q‖ < r) (θ ψ : ℝ)
    (vl vk : ball (0 : ℂ) r) (hl : l t = u vl) (hk : k t = u vk)
    (hVl : vl.val = q*unitDirection θ) (hVk : vk.val = q*unitDirection ψ) :
    ∃ A : NativePeriodEndArc l k, A.t = t ∧ A.arc = branchDiskCircleArc (X := X) u q hq θ ψ := by
  let D := TopCat.of (ball (0 : ℂ) r)
  let U : D ⟶ X := TopCat.ofHom u
  obtain ⟨l',hLl,hLa,hLb⟩ := compactPeriod_radius_cut_chart_path U hu l t hL
  obtain ⟨k',hKk,hKa,hKb⟩ := compactPeriod_radius_cut_chart_path U hu k t hK
  have hStart : l' 0 = k' 0 := hu.injective (hLa.trans (h₀.symm.trans hKa.symm))
  let g := branchDiskCircleArc (X := D) (ContinuousMap.id _) q hq θ ψ
  have hg₀ : g 0 = l' 1 := by
    obtain ⟨_,hg⟩ := branchDiskCircleArc_angle (X := D) (ContinuousMap.id _) q hq θ ψ 0
    have he : (g 0).val = vl.val := by
      rw [hg]
      change q*unitDirection (coordinateIntervalPath θ ψ 0) = _
      rw [coordinateIntervalPath_zero,hVl]
    exact (Subtype.ext he).trans (hu.injective (hLb.trans hl)).symm
  have hg₁ : g 1 = k' 1 := by
    obtain ⟨_,hg⟩ := branchDiskCircleArc_angle (X := D) (ContinuousMap.id _) q hq θ ψ 1
    have he : (g 1).val = vk.val := by
      rw [hg]
      change q*unitDirection (coordinateIntervalPath θ ψ 1) = _
      rw [coordinateIntervalPath_one,hVk]
    exact (Subtype.ext he).trans (hu.injective (hKb.trans hk)).symm
  exact ⟨⟨r,hr,u,t,ht,ht',g,l',k',hLl,hKk,hStart,hg₀,hg₁⟩,rfl,arcTip_assemble (Y := X) u q hq θ ψ⟩

def periodOppositeTime (t : unitInterval) : unitInterval :=
  ⟨1-t.val,⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩⟩

theorem periodReverseTime_value (w : TopCat.I) :
    (affineTimePath 1 0 w).down.val = 1-w.down.val := by
  change ((0:ℝ)-1)*w.down.val+1 = 1-w.down.val
  ring

private theorem period_reversed_cut (t : unitInterval) :
    affineTimePath 1 0 ≫ affineTimePath 0 t ≫ affineTimePath 1 0 =
      affineTimePath (periodOppositeTime t) 1 := by
  apply TopCat.ext
  intro w
  apply ULift.ext
  apply Subtype.ext
  change (affineTimePath 1 0 (affineTimePath 0 t (affineTimePath 1 0 w))).down.val = _
  rw [periodReverseTime_value]
  change 1-((t.val-0)*(affineTimePath 1 0 w).down.val+0) = (1-(1-t.val))*w.down.val+(1-t.val)
  rw [periodReverseTime_value]
  ring

private theorem period_reversed_cut_path {X D : TopCat.{0}} (u : D ⟶ X)
    (t : unitInterval) (a : TopCat.I ⟶ X) (l : TopCat.I ⟶ D)
    (h : affineTimePath 0 t ≫ (affineTimePath 1 0 ≫ a) = l ≫ u) :
    affineTimePath (periodOppositeTime t) 1 ≫ a = (affineTimePath 1 0 ≫ l) ≫ u := by
  rw [← period_reversed_cut,Category.assoc,Category.assoc,h,Category.assoc]

private theorem rev₀ {Y : TopCat.{0}} (f : TopCat.I ⟶ Y) : (affineTimePath 1 0 ≫ f) 0 = f 1 := by
  change f (affineTimePath 1 0 0) = f 1
  rw [(affineTimePath_endpoint 1 0).1]
  rfl

private theorem rev₁ {Y : TopCat.{0}} (f : TopCat.I ⟶ Y) : (affineTimePath 1 0 ≫ f) 1 = f 0 := by
  change f (affineTimePath 1 0 1) = f 0
  rw [(affineTimePath_endpoint 1 0).2]
  rfl

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev M := (compactPeriodVariety b p hp).analyticSpace
private abbrev d := (compactPeriodVariety b p hp).complexDimension

theorem compactPeriodCurveIntersection_of_endpoint_arcs
    (a c l k : TopCat.I ⟶ X b p hp) (ha₀ : c 0 = a 0) (ha₁ : c 1 = a 1)
    (hl₀ : k 0 = l 0) (hl₁ : k 1 = l 1)
    (A : ∀ i : Bool, NativePeriodEndArc (outgoingIntervalEdge l k i false) (outgoingIntervalEdge l k i true))
    (active flip : Bool → Bool)
    (G : ∀ i : {i : Bool // active i = true}, IntervalEndCrossing (M := M b p hp) (d b p hp)
      (compactPeriod_complexDimension b p hp)
      (outgoingIntervalEdge a c i.val (flip i.val)) (outgoingIntervalEdge a c i.val (!(flip i.val))) (A i.val).arc)
    (hCenters : Function.Injective (fun i => (G i).P 0))
    (hSep : Disjoint (range a ∪ range c)
      (range (affineTimePath (A false).t.down (periodOppositeTime (A true).t.down) ≫ k) ∪
       range (affineTimePath (A false).t.down (periodOppositeTime (A true).t.down) ≫ l)))
    (hMeet : ∀ i (w : TopCat.I), (A i).arc w ∈ range a ∪ range c →
      ∃ h : active i = true, (A i).arc w = (G ⟨i,h⟩).P 0) :
    let s (i : Bool) : ℚ := if active i then
        if i = flip i then polarBoxOrientationScale else -polarBoxOrientationScale else 0
    compactPeriodCurveIntersection b p hp
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c ha₀ ha₁))
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k hl₀ hl₁)) =
      s false - s true := by
  intro s
  let A₀ := A false
  let A₁ := A true
  let u : TopCat.of (ball (0 : ℂ) A₀.r) ⟶ X b p hp := TopCat.ofHom A₀.u
  let v : TopCat.of (ball (0 : ℂ) A₁.r) ⟶ X b p hp := TopCat.ofHom A₁.u
  let : ContractibleSpace (ball (0 : ℂ) A₀.r) :=
    (convex_ball (0 : ℂ) A₀.r).contractibleSpace ⟨0,mem_ball_self A₀.radius_pos⟩
  let : ContractibleSpace (ball (0 : ℂ) A₁.r) :=
    (convex_ball (0 : ℂ) A₁.r).contractibleSpace ⟨0,mem_ball_self A₁.radius_pos⟩
  let t := periodOppositeTime A₁.t.down
  have hTM : A₀.t.down ≤ t := by
    change A₀.t.down.val ≤ 1-A₁.t.down.val
    linarith only [A₀.time_lt_half,A₁.time_lt_half]
  have hL₁ := period_reversed_cut_path v A₁.t.down l A₁.lCut A₁.left_cut
  have hK₁ := period_reversed_cut_path v A₁.t.down k A₁.kCut A₁.right_cut
  have hStart₁ : (affineTimePath 1 0 ≫ A₁.kCut) 1 = (affineTimePath 1 0 ≫ A₁.lCut) 1 :=
    (rev₁ A₁.kCut).trans (A₁.common_start.symm.trans (rev₁ A₁.lCut).symm)
  obtain ⟨z,hz,hClass⟩ := periodPathsDifference_replace_both_outward_arcs u v l k hl₀ hl₁
    A₀.t.down t A₀.t.down t hTM hTM A₀.lCut A₀.kCut A₀.g
    (affineTimePath 1 0 ≫ A₁.lCut) (affineTimePath 1 0 ≫ A₁.kCut) A₁.g
    A₀.left_cut A₀.right_cut hL₁ hK₁ A₀.common_start.symm hStart₁ A₀.arc_start A₀.arc_end
    (A₁.arc_start.trans (rev₀ A₁.lCut).symm) (A₁.arc_end.trans (rev₀ A₁.kCut).symm)
  have h := compactCurveIntervalDifference_signedEndpoint_pairing_dim (M := M b p hp)
    (d b p hp) (compactPeriod_complexDimension b p hp) a c ha₀ ha₁
    (affineTimePath A₀.t.down t ≫ k) (affineTimePath A₀.t.down t ≫ l) (fun i => (A i).arc)
    active flip G hCenters hSep hMeet z hz
  let f := compactPeriodCurveIntersection b p hp
    (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c ha₀ ha₁))
  exact (congrArg f hClass).symm.trans h

#print axioms compactPeriodCurveIntersection_of_endpoint_arcs

end

end MumfordUpstream.CyclicPeriodCompactCurve
