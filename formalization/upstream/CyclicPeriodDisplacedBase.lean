import MumfordUpstream.CyclicPeriodSquareLift
import MumfordUpstream.CyclicPeriodDeckBranchDisk

/-! A piecewise linear displacement of a real interval, preserving
each endpoint and its prescribed nearby straight segment. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The real interval is the bottom edge of the homotopy. At positive
time its open segment moves into the upper half-plane. -/
def displacedRealInterval (a σ ε : ℝ) (s : ℝ × ℝ) : ℂ :=
  (a : ℂ) + (s.1 : ℂ)*σ +
    ((ε*s.2*min s.1 (1-s.1) : ℝ) : ℂ)*Complex.I

theorem continuous_displacedRealInterval (a σ ε : ℝ) :
    Continuous (displacedRealInterval a σ ε) := by
  unfold displacedRealInterval
  fun_prop

theorem displacedRealInterval_zero (a σ ε v : ℝ) :
    displacedRealInterval a σ ε (0,v) = (a : ℂ) := by
  simp [displacedRealInterval]

theorem displacedRealInterval_one (a σ ε v : ℝ) :
    displacedRealInterval a σ ε (1,v) = ((a+σ : ℝ) : ℂ) := by
  simp [displacedRealInterval,Complex.ofReal_add]

theorem displacedRealInterval_initial (a σ ε t : ℝ) :
    displacedRealInterval a σ ε (t,0) = (a : ℂ)+(t : ℂ)*σ := by
  simp [displacedRealInterval]

theorem displacedRealInterval_left_segment (a σ ε t v : ℝ) (ht : t ≤ 1/2) :
    displacedRealInterval a σ ε (t,v) = (a : ℂ) + (t : ℂ)*(σ+((ε*v : ℝ) : ℂ)*Complex.I) := by
  unfold displacedRealInterval
  simp only [min_eq_left (show t ≤ 1-t by linarith),Complex.ofReal_mul]
  ring

theorem displacedRealInterval_right_segment (a σ ε t v : ℝ) (ht : t ≤ 1/2) :
    displacedRealInterval a σ ε (1-t,v) =
      ((a+σ : ℝ) : ℂ) + (t : ℂ)*(-σ+((ε*v : ℝ) : ℂ)*Complex.I) := by
  unfold displacedRealInterval
  simp only [show 1-(1-t) = t by ring,min_eq_right (show t ≤ 1-t by linarith),
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg]
  ring

theorem displacedRealInterval_im_pos (a σ ε t v : ℝ)
    (hε : 0 < ε) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) :
    0 < (displacedRealInterval a σ ε (t,v)).im := by
  have hmin : 0 < min t (1-t) := lt_min ht.1 (sub_pos.mpr ht.2)
  simpa [displacedRealInterval,Complex.mul_im] using mul_pos (mul_pos hε hv) hmin

/-- The displaced family avoids all marked branch points in the
open interval, including at time zero by the hypothesis on the
original real interval. -/
theorem displacedRealInterval_avoids_branches
    (p : IncidenceIndex → ℂ) (hReal : ∀ i, (p i).im = 0)
    (a σ ε : ℝ) (hε : 0 < ε)
    (hBase : ∀ t ∈ Ioo (0 : ℝ) 1, (a : ℂ)+(t : ℂ)*σ ∉ range p) :
    ∀ s ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, displacedRealInterval a σ ε s ∉ range p := by
  rintro ⟨t,v⟩ ⟨ht,hv⟩
  by_cases h : v = 0
  · subst v
    rw [displacedRealInterval_initial]
    exact hBase t ht
  · rintro ⟨i,hi⟩
    have hp := displacedRealInterval_im_pos a σ ε t v hε ht
      (lt_of_le_of_ne hv.1 (Ne.symm h))
    rw [← hi,hReal] at hp
    exact (lt_irrefl _ hp)

private abbrev openUnitInterval := Ioo (0 : ℝ) 1
private abbrev innerStrip := openUnitInterval ×ˢ (Icc (0 : ℝ) 1)

/-- The displaced base family lifts to a genuine homotopy of the
given interval, with both original ramification endpoints fixed. -/
theorem exists_compactPeriod_displaced_realInterval
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (hReal : ∀ i, (p i).im = 0)
    (a σ ε : ℝ) (hε : 0 < ε)
    (hBase : ∀ t ∈ openUnitInterval, (a : ℂ)+(t : ℂ)*σ ∉ range p)
    (g : C(unitInterval, schemeComplexPoints (compactPeriodOver b p hp)))
    (l₀ : C(openUnitInterval,unbranchedCover b p))
    (hl₀ : ∀ t : openUnitInterval, (l₀ t).val.1 = (a : ℂ)+(t.val : ℂ)*σ)
    (hg₀ : ∀ t : openUnitInterval, g ⟨t.val,Ioo_subset_Icc_self t.property⟩ =
      compactPeriodPathInclusion b p hp (l₀ t))
    (t₀ : openUnitInterval) :
    ∃ F : C(closedIntervalSquare, schemeComplexPoints (compactPeriodOver b p hp)),
      (∀ t : unitInterval, F ⟨(t.val,0),⟨t.property,by simp⟩⟩ = g t) ∧
      (∀ v : unitInterval, F ⟨(0,v.val),⟨by simp,v.property⟩⟩ = g 0 ∧
        F ⟨(1,v.val),⟨by simp,v.property⟩⟩ = g 1) ∧
      ∀ s : closedIntervalSquare, schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (F s) = finiteParameterPoint (displacedRealInterval a σ ε s.val) := by
  let X := schemeComplexPoints (compactPeriodOver b p hp)
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let H := displacedRealInterval a σ ε
  let j₀ : C(openUnitInterval,innerStrip) :=
    ⟨fun t => ⟨(t.val,0),⟨t.property,by simp⟩⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let r := j₀ t₀
  have hr : (l₀ t₀).val.1 = H r.val :=
    (hl₀ t₀).trans (displacedRealInterval_initial a σ ε t₀.val).symm
  obtain ⟨F,l,hL,hInc,hPro⟩ := exists_compactPeriod_interval_homotopy_lift b p hp H
    (continuous_displacedRealInterval a σ ε)
    (displacedRealInterval_avoids_branches p hReal a σ ε hε hBase) r (l₀ t₀) hr
  let ℓ := l.comp j₀
  let j := compactPeriodPathInclusion b p hp
  have hProj (t : openUnitInterval) : (ℓ t).val.1 = (a : ℂ)+(t.val : ℂ)*σ := by
    have h := hPro ⟨(t.val,0),⟨Ioo_subset_Icc_self t.property,by simp⟩⟩
    have he : F ⟨(t.val,0),⟨Ioo_subset_Icc_self t.property,by simp⟩⟩ = j (ℓ t) :=
      hInc (j₀ t)
    rw [he,compactPeriodProjection_pathInclusion] at h
    dsimp only [H] at h
    rw [displacedRealInterval_initial] at h
    exact finiteParameterPoint_injective h
  let f : C(openUnitInterval,unbranchedBase p) :=
    ⟨fun t => ⟨(a : ℂ)+(t.val : ℂ)*σ,hBase t.val t.property⟩,
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
        continuous_const)).subtype_mk _⟩
  let : ContractibleSpace openUnitInterval := (convex_Ioo _ _).contractibleSpace ⟨t₀.val,t₀.property⟩
  let : LocallyPathConnectedSpace openUnitInterval := isOpen_Ioo.locallyPathConnectedSpace
  obtain ⟨h,_,hUnique⟩ := (isCoveringMap_unbranchedProjection b p).existsUnique_continuousMap_lifts
    f t₀ (l₀ t₀) (Subtype.ext (hl₀ t₀))
  have hℓ : ℓ = l₀ :=
    (hUnique ℓ ⟨hL,funext (fun t => Subtype.ext (hProj t))⟩).trans
      (hUnique l₀ ⟨rfl,funext (fun t => Subtype.ext (hl₀ t))⟩).symm
  let B : C(unitInterval,X) := F.comp
    ⟨fun t => ⟨(t.val,0),⟨t.property,by simp⟩⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let A : Set unitInterval := Subtype.val ⁻¹' openUnitInterval
  have hAeq : Set.EqOn B g A := by
    intro t ht
    let w : openUnitInterval := ⟨t.val,ht⟩
    have he : B t = j (ℓ w) := hInc (j₀ w)
    rw [he,hℓ]
    exact (hg₀ w).symm
  have hDense : Dense A := by
    intro t
    rw [closure_subtype]
    have hIm : (Subtype.val : unitInterval → ℝ) '' A = openUnitInterval := by
      ext s
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact hw
      · intro h
        exact ⟨⟨s,Ioo_subset_Icc_self h⟩,h,rfl⟩
    rw [hIm,closure_Ioo zero_ne_one]
    exact t.property
  have hBottom (t : unitInterval) : F ⟨(t.val,0),⟨t.property,by simp⟩⟩ = g t :=
    hAeq.closure B.continuous g.continuous (hDense t)
  have hLeft (t : unitInterval) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (F ⟨(0,t.val),⟨by simp,t.property⟩⟩) = finiteParameterPoint (a : ℂ) := by
    rw [hPro]
    exact congrArg finiteParameterPoint (displacedRealInterval_zero a σ ε t.val)
  have hRight (t : unitInterval) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (F ⟨(1,t.val),⟨by simp,t.property⟩⟩) = finiteParameterPoint ((a+σ : ℝ) : ℂ) := by
    rw [hPro]
    exact congrArg finiteParameterPoint (displacedRealInterval_one a σ ε t.val)
  refine ⟨F,hBottom,fun v => ⟨?_,?_⟩,hPro⟩
  · exact (compactPeriod_liftedSquare_endpoint_const b p hp F 0 (finiteParameterPoint (a : ℂ))
      hLeft v 0).trans (hBottom 0)
  · exact (compactPeriod_liftedSquare_endpoint_const b p hp F 1 (finiteParameterPoint ((a+σ : ℝ) : ℂ))
      hRight v 0).trans (hBottom 1)

#print axioms displacedRealInterval_avoids_branches
#print axioms displacedRealInterval_left_segment
#print axioms displacedRealInterval_right_segment
#print axioms exists_compactPeriod_displaced_realInterval

end

end MumfordUpstream.CyclicPeriodCompactCurve
