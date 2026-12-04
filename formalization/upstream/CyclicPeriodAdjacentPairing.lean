import MumfordUpstream.AdjacentIntervalSingleCrossing
import MumfordUpstream.CyclicPeriodAdjacentContact
import MumfordUpstream.CyclicPeriodBranchRadiusCut
import MumfordUpstream.CyclicPeriodNativeIntervalIntersection

/-! The native rational pairing for adjacent lifts with the prescribed
single-crossing order of their four branch rays. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.LocalHomology
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev M := (V b p hp).analyticSpace
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev dimension := (V b p hp).complexDimension
private abbrev square (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R

/-- The two original rational interval differences pair on their
native compact normalization. The explicit ray order makes the
regularizing arc cross exactly the first of the two positive lifts. -/
theorem compactPeriodCurveIntersection_adjacent_singleCrossing
    (i : IncidenceIndex) (a c l k : TopCat.I ⟶ X b p hp)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (g₀ : k 0 = l 0) (g₁ : k 1 = l 1)
    (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hA : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hC : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (c t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hL : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    (hK : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (k t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r,M b p hp)) (hu : IsOpenEmbedding u)
    (hProj : ∀ z : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u z) =
        finiteParameterPoint (branchParameter b p i z.val))
    (q : ℂ) (hq₀ : q ≠ 0) (hq : ‖q‖ < r)
    (θ ψ φ : ℝ) (hθ : θ < 0) (hψ : 0 < ψ) (hθπ : -Real.pi < θ) (hψπ : ψ < Real.pi)
    (hφπ : -Real.pi < φ ∧ φ ≤ Real.pi) (hφ : φ ∉ Icc θ ψ)
    (ta tc tl tk : TopCat.I) (hTL : 0 < tl.down.val) (hTK : 0 < tk.down.val)
    (za zc zl zk : ball (0 : ℂ) r)
    (hZa : za.val = q) (hZc : zc.val = q * unitDirection φ)
    (hZl : zl.val = q * unitDirection θ) (hZk : zk.val = q * unitDirection ψ)
    (hTa : a ta = u za) (hTc : c tc = u zc)
    (hTl : l tl = u zl) (hTk : k tk = u zk)
    (hShortL : ∀ t : TopCat.I, t.down.val ≤ tl.down.val → l t ∈ range u)
    (hShortK : ∀ t : TopCat.I, t.down.val ≤ tk.down.val → k t ∈ range u)
    (P : OpenPartialHomeomorph (ℝ × ℝ) (M b p hp)) (R : ℝ) (hR : 0 < R)
    (hBox : square R ⊆ P.source)
    (hPoint : P 0 = a ta)
    (hSrc : 0 ∈ (planeCoordinates.toOpenPartialHomeomorph.trans P).source)
    (hOrientation : (openPartialLocalHomologyIsoTo
        (X := TopCat.of TransverseSquareOrientation.RealPlane) (Y := TopCat.of (M b p hp))
        (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) hSrc rfl 2).hom
        (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun n => ↥(localSingularHomology (TopCat.of (M b p hp)) (P 0) n))
          (congrArg (2 * ·) (compactPeriod_complexDimension b p hp)))
        (complexCanonicalLocalClass (p := dimension b p hp) (P 0)))
    (hAxis : ∀ z ∈ square R, P z ∈ range a → z.2 = 0)
    (hAvoid : ∀ t : TopCat.I, c t ∉ P '' square R)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (hτMono : StrictMono τ)
    (hForward : ∀ v ∈ Icc (-R) R,
      ∃ hv : τ v ∈ Icc (0 : ℝ) 1, P (v,0) = a (ULift.up ⟨τ v,hv⟩))
    (hBackward : ∀ z ∈ square R, ∀ w : TopCat.I, P z = a w → w.down.val = τ z.1)
    (hPolar : ∀ z ∈ square R,
      ∃ hz : q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) ∈ ball (0 : ℂ) r,
        P z = u ⟨q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I),hz⟩) :
    compactPeriodCurveIntersection b p hp
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k g₀ g₁)) =
        (polarBoxOrientationScale : ℚ) := by
  let D := TopCat.of (ball (0 : ℂ) r)
  let u' : D ⟶ X b p hp := TopCat.ofHom u
  obtain ⟨r₀,hr₀,hrA,hrB⟩ := compactPeriod_radius_cut_chart_path u' hu l tl hShortL
  obtain ⟨r₁,hr₁,hsA,hsB⟩ := compactPeriod_radius_cut_chart_path u' hu k tk hShortK
  have hrs : r₁ 0 = r₀ 0 := hu.injective (hsA.trans (g₀.trans hrA.symm))
  let g := branchDiskCircleArc (X := D) (ContinuousMap.id (ball (0 : ℂ) r)) q hq θ ψ
  have hEq : g ≫ u' = branchDiskCircleArc (X := X b p hp) u q hq θ ψ := by
    apply TopCat.ext
    intro t
    obtain ⟨h,h₀'⟩ := branchDiskCircleArc_angle (X := D) (ContinuousMap.id (ball (0 : ℂ) r)) q hq θ ψ t
    obtain ⟨h',h₁'⟩ := branchDiskCircleArc_angle (X := X b p hp) u q hq θ ψ t
    change u (g t) = _
    rw [h₀',h₁']
    rfl
  have hg₀ : g 0 = r₀ 1 := by
    have h := (branchDiskCircleArc_angle (X := D) (ContinuousMap.id (ball (0 : ℂ) r)) q hq θ ψ 0)
    obtain ⟨hMem,hVal⟩ := h
    have he : (g 0).val = zl.val := by
      rw [hVal]
      change q * unitDirection (coordinateIntervalPath θ ψ 0) = zl.val
      rw [coordinateIntervalPath_zero,hZl]
    exact (Subtype.ext he).trans (hu.injective (hrB.trans hTl)).symm
  have hg₁ : g 1 = r₁ 1 := by
    obtain ⟨hMem,hVal⟩ := branchDiskCircleArc_angle (X := D) (ContinuousMap.id (ball (0 : ℂ) r)) q hq θ ψ 1
    have he : (g 1).val = zk.val := by
      rw [hVal]
      change q * unitDirection (coordinateIntervalPath θ ψ 1) = zk.val
      rw [coordinateIntervalPath_one,hZk]
    exact (Subtype.ext he).trans (hu.injective (hsB.trans hTk)).symm
  let f := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hDis (j : TopCat.I ⟶ X b p hp)
      (hj : ∀ t : TopCat.I, f (j t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) :
      Disjoint (range j) (range (affineTimePath tl.down 1 ≫ l) ∪ range (affineTimePath tk.down 1 ≫ k)) := by
    apply disjoint_union_right.mpr
    exact ⟨disjoint_opposite_real_interval_tail f finiteParameterPoint finiteParameterPoint_injective
      j l (p i) σ η hσ hη hj hL tl.down hTL,
      disjoint_opposite_real_interval_tail f finiteParameterPoint finiteParameterPoint_injective
      j k (p i) σ η hσ hη hj hK tk.down hTK⟩
  have hSep := disjoint_union_left.mpr ⟨hDis a hA,hDis c hC⟩
  have hMeet (t : TopCat.I) (ht : branchDiskCircleArc (X := X b p hp) u q hq θ ψ t ∈ range a ∪ range c) :
      branchDiskCircleArc (X := X b p hp) u q hq θ ψ t = P 0 :=
    (compactPeriod_adjacentCircle_contacts b p hp i u hu.injective hProj a c σ hσ.ne'
      hA hC ta tc za zc hTa hTc q hq₀ hq hZa θ ψ φ (hθ.trans hψ).le hθπ hψπ hφπ hφ hZc t ht).trans
      hPoint.symm
  exact compactCurveIntervalDifference_oneCrossing_pairing (M := M b p hp) (dimension b p hp)
    (compactPeriod_complexDimension b p hp) a c l k h₀ h₁ g₀ g₁ P R hR hBox hSrc hOrientation
      hAxis hAvoid τ hτ hτMono hForward hBackward hr u hu.injective q hq₀ hq hPolar θ ψ hθ hψ hθπ hψπ
      tl.down tk.down r₀ r₁ g hr₀ hr₁ hrs hg₀ hg₁ hEq hSep hMeet

#print axioms compactPeriodCurveIntersection_adjacent_singleCrossing

end

end MumfordUpstream.CyclicPeriodCompactCurve
