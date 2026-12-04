import MumfordUpstream.CyclicPeriodFiniteBranchPath
import MumfordUpstream.CyclicPeriodPunctureLimit
import MumfordUpstream.CyclicPeriodCompactMarkingExtension
import Mathlib.Topology.Homotopy.Lifting

/-! A completely ramified finite branch joins all lifts above a nearby
base point. Path lifting then connects the entire native cyclic cover. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry Set Metric Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

include hp in
/-- The unbranched part of the original Gaussian or Eisenstein curve
is path-connected. The point indexed by the second set of branches has
ramification order equal to the full degree of the cover. -/
theorem unbranchedPeriodCover_pathConnectedSpace : PathConnectedSpace (unbranchedCover b p) := by
  let i : IncidenceIndex := Sum.inr 0
  have hi : ramificationIndex b i = b.coverDegree := by
    simp [ramificationIndex, branchExponent, i]
  obtain ⟨r, hr, u, P, c, _, _, hCoord⟩ := finiteBranchChart_equation b p hp i
  let s := finiteBranchCircle r hr 0
  let x₀ := c s
  let f := unbranchedProjection b p
  have hDim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  let : PathConnectedSpace (unbranchedBase p) := isPathConnected_iff_pathConnectedSpace.mp
    ((finite_range p).countable.isPathConnected_compl_of_one_lt_rank hDim)
  let : PathConnectedSpace (finitePuncturedDisk r) := isPathConnected_iff_pathConnectedSpace.mp
    (finitePuncturedDisk_isPathConnected hr)
  have hY₀ : x₀.val.2 ≠ 0 := by
    intro h
    have hv := x₀.property.2
    rw [h, zero_pow b.coverDegree_ne_zero] at hv
    exact (unbranched_coverEvaluation_ne_zero b p _ x₀.property.1) hv.symm
  have hfibre (x : unbranchedCover b p) (hx : f x = f x₀) : Joined x x₀ := by
    have hbase : x.val.1 = x₀.val.1 := congrArg Subtype.val hx
    let a := x.val.2 / x₀.val.2
    have ha : a ^ b.coverDegree = 1 := by
      have hpow : x.val.2 ^ b.coverDegree = x₀.val.2 ^ b.coverDegree := by
        rw [x.property.2, x₀.property.2, hbase]
      change (x.val.2 / x₀.val.2) ^ b.coverDegree = 1
      rw [div_pow, hpow, div_self (pow_ne_zero _ hY₀)]
    have hNorm := Complex.norm_eq_one_of_pow_eq_one ha b.coverDegree_ne_zero
    have hA : a ≠ 0 := by
      intro hz
      simp [hz] at hNorm
    let t : finitePuncturedDisk r := ⟨a * s.val, by
      refine ⟨?_, mul_ne_zero hA s.property.2⟩
      rw [mem_ball_zero_iff, norm_mul, hNorm, one_mul]
      exact mem_ball_zero_iff.mp s.property.1⟩
    have hb : branchParameter b p i t.val = branchParameter b p i s.val := by
      simp [t, branchParameter, hi, mul_pow, ha]
    have hc : c t = x := by
      apply Subtype.ext
      rw [(hCoord t).1]
      apply Prod.ext
      · exact hb.trans (((congrArg Prod.fst (hCoord s).1).symm).trans hbase.symm)
      · change (a * s.val) * u (branchParameter b p i t.val) = x.val.2
        have h : x₀.val.2 = s.val * u (branchParameter b p i s.val) :=
          congrArg Prod.snd (hCoord s).1
        rw [hb, mul_assoc, ← h]
        exact div_mul_cancel₀ _ hY₀
    rw [← hc]
    obtain ⟨γ⟩ := PathConnectedSpace.joined t s
    exact ⟨γ.map c.continuous⟩
  have hjoin (x : unbranchedCover b p) : Joined x x₀ := by
    let γ := PathConnectedSpace.somePath (f x) (f x₀)
    obtain ⟨G, hG, h₀⟩ := (isCoveringMap_unbranchedProjection b p).exists_path_lifts
      γ.toContinuousMap x γ.source
    have hEnd : f (G 1) = f x₀ := (congrFun hG 1).trans γ.target
    have hPath : Path x (G 1) := ⟨G, h₀, rfl⟩
    exact (show Joined x (G 1) from ⟨hPath⟩).trans (hfibre _ hEnd)
  exact ⟨⟨x₀⟩, fun x y => (hjoin x).trans (hjoin y).symm⟩

/-- The compact normalization is path-connected on its actual
complex-point topology, by density of the connected unbranched cover. -/
theorem compactPeriodPoints_pathConnectedSpace :
    PathConnectedSpace (schemePointSpace (compactPeriodOver b p hp)) := by
  let X := schemePointSpace (compactPeriodOver b p hp)
  let : PathConnectedSpace (unbranchedCover b p) := unbranchedPeriodCover_pathConnectedSpace b p hp
  have hDense := compactPeriodPathInclusion_denseRange b p hp
  have hImage : IsConnected (range (unbranchedPeriodInclusion b p hp)) := by
    rw [← Set.image_univ]
    exact isConnected_univ.image _ (unbranchedPeriodInclusion b p hp).hom.continuous.continuousOn
  let hConnected : ConnectedSpace X := connectedSpace_iff_univ.mpr
    (by rw [← hDense.closure_eq]; exact hImage.closure)
  let : IsIntegral (compactPeriodOver b p hp).left := compactPeriodCurve_isIntegral b p hp
  let : Smooth (compactPeriodOver b p hp).hom := (compactPeriodSmoothProjectivePresentation b p hp).smooth
  let E := NativeModel (compactPeriodOver b p hp)
  let : ChartedSpace E X := IntrinsicSmoothSchemeManifold.nativeSmoothSchemeChartedSpace
    (compactPeriodOver b p hp)
  let hLocal : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  change PathConnectedSpace X
  exact @PathConnectedSpace.of_locallyPathConnectedSpace X _ hLocal hConnected

#print axioms unbranchedPeriodCover_pathConnectedSpace
#print axioms compactPeriodPoints_pathConnectedSpace

end

end MumfordUpstream.CyclicPeriodCompactCurve
