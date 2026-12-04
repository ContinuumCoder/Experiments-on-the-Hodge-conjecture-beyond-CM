import MumfordUpstream.PolarCircleClipping
import MumfordUpstream.CyclicPeriodSupportedIntersection

/-! Evaluation of an original circular arc crossing one isolated strip. -/

namespace MumfordUpstream

open CategoryTheory Set Metric TopologicalSpace
open Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev square (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R
private abbrev strip (R : ℝ) := Ioo (-R) R ×ˢ Ioo (-(R/2)) (R/2)

/-- When the carrying open confines an actual circular arc to its
vertical crossing strip, its visits to the compact support have the
angular bound of the horizontal band. -/
theorem circleArc_support_in_angularBand
    (X : TopCat.{0}) [T2Space X] {r : ℝ}
    (u : C(ball (0 : ℂ) r, X)) (hU : Function.Injective u)
    (q : ℂ) (hq₀ : q ≠ 0) (hq : ‖q‖ < r)
    (P : OpenPartialHomeomorph (ℝ × ℝ) X) (R : ℝ) (hR : 0 < R) (hRπ : R/2 < Real.pi)
    (hP : ∀ z ∈ square R,
      ∃ hz : q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) ∈ ball (0 : ℂ) r,
        P z = u ⟨q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I),hz⟩)
    (U : Opens X) (W : Opens U) (e : ↥(strip R) ≃ₜ W)
    (he : ∀ z : strip R, (e z).val.val = P z.val)
    (K : Compacts U) (v : ℝ)
    (hBand : ∀ x : W, x.val ∈ (K : Set U) → |(e.symm x).val.2| ≤ v)
    (s t : ℝ) (hst : s ≤ t) (hsπ : -Real.pi < s) (htπ : t < Real.pi) :
    let p := branchDiskCircleArc u q hq s t
    (∀ z : TopCat.I, p z ∈ U → ∃ w : strip R, P w.val = p z) →
    ∀ z : TopCat.I, p z ∈ (CompactSupportExcision.openSupportImage (X := X) U K : Set X) →
      |coordinateIntervalPath s t z| ≤ v := by
  intro p hCov z hz
  obtain ⟨x,hx,hxz⟩ := hz
  have hzU : p z ∈ U := hxz ▸ x.property
  obtain ⟨w,hw⟩ := hCov z hzU
  have hwSq : w.val ∈ square R := by
    have hHalf := (half_lt_self hR).le
    exact ⟨⟨w.property.1.1.le,w.property.1.2.le⟩,
      ⟨(neg_le_neg hHalf).trans w.property.2.1.le,w.property.2.2.le.trans hHalf⟩⟩
  obtain ⟨_,k,hAngle⟩ := (branchDiskCircleArc_polarCoordinates u hU q hq₀ hq s t P R hP
    w.val hwSq z).mp hw
  have ha := coordinateIntervalPath_mem_Icc s t hst z
  have hA₀ : -Real.pi < coordinateIntervalPath s t z := hsπ.trans_le ha.1
  have hA₁ : coordinateIntervalPath s t z < Real.pi := ha.2.trans_lt htπ
  have hY₀ : -Real.pi < w.val.2 := (neg_lt_neg hRπ).trans w.property.2.1
  have hY₁ : w.val.2 < Real.pi := w.property.2.2.trans hRπ
  have hk : k = 0 := by
    by_contra hk
    have h' : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases h' with hNeg | hPos
    · have hN : (k : ℝ) ≤ -1 := by exact_mod_cast hNeg
      have hM := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 2*Real.pi)
      linarith only [hAngle,hY₀,hA₁,hM]
    · have hN : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hPos
      have hM := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 2*Real.pi)
      linarith only [hAngle,hY₁,hA₀,hM]
  have hAng : w.val.2 = coordinateIntervalPath s t z := by simpa [hk] using hAngle
  have hwK : (e w).val ∈ (K : Set U) := by
    have hEq : (e w).val = x := Subtype.ext ((he w).trans (hw.trans hxz.symm))
    rwa [hEq]
  have hb := hBand (e w) hwK
  rwa [e.symm_apply_apply,hAng] at hb

/-- The original circle arc has the single upward jump when its
intersection with the chosen compact support is confined to the
central angular band of the isolated strip. -/
theorem compactSupportOpenStage_circleArc_eval
    (X : TopCat.{0}) [T2Space X] {r : ℝ}
    (u : C(ball (0 : ℂ) r, X)) (q : ℂ) (hq : ‖q‖ < r)
    (P : OpenPartialHomeomorph (ℝ × ℝ) X) (R : ℝ) (hR : 0 < R)
    (hP : ∀ z ∈ square R,
      ∃ hz : q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) ∈ ball (0 : ℂ) r,
        P z = u ⟨q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I),hz⟩)
    (U : Opens X) (W : Opens U) (e : ↥(strip R) ≃ₜ W)
    (he : ∀ z : strip R, (e z).val.val = P z.val)
    (K : Compacts U) (α : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (v : ℝ) (hv : 0 ≤ v) (hvR : v < R/2)
    (s t : ℝ) (hs : s ≤ -(R/2)) (ht : R/2 ≤ t)
    (jump : ℚ) :
    let i := Opens.inclusion' (X := X) U
    let j := subspaceInclusion (TopCat.of U) (W : Set U)
    let A := ({w : W | |(e.symm w).val.2| ≤ v} : Set W)ᶜ
    let L := CompactSupportExcision.openSupportImage (X := X) U K
    let p := branchDiskCircleArc u q hq s t
    ∀ (hK : Set.MapsTo j A (K : Set U)ᶜ),
      (∀ z : TopCat.I, p z ∈ (L : Set X) → |coordinateIntervalPath s t z| ≤ v) →
      (∀ (a : TopCat.I ⟶ TopCat.of W) (ha₀ : a 0 ∈ A) (ha₁ : a 1 ∈ A),
        (e.symm (a 0)).val.2 < 0 → 0 < (e.symm (a 1)).val.2 →
        relativeHomologyEvaluation Q (TopCat.of W) A 1 (relativeSingularCohomologyMap Q j hK 1 α)
          (ChainRepresentatives.chainClass _ 1 (relativePathCycle a ha₀ ha₁)) = jump) →
      ∀ (hp₀ : p 0 ∉ (L : Set X)) (hp₁ : p 1 ∉ (L : Set X)),
      relativeHomologyEvaluation Q X (L : Set X)ᶜ 1
        ((CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv α)
        (ChainRepresentatives.chainClass _ 1 (relativePathCycle p hp₀ hp₁)) = jump := by
  intro i j A L p hK hSupport hJump hp₀ hp₁
  let h := (v+R/2)/2
  have hvh : v < h := by dsimp [h]; linarith
  have hh : 0 < h := hv.trans_lt hvh
  have hhR : h < R/2 := by dsimp [h]; linarith
  have hst : s < t := by linarith
  have hs' : s ≤ -h := hs.trans (neg_lt_neg hhR).le
  have ht' : h ≤ t := hhR.le.trans ht
  obtain ⟨a,b,hab,hAngA,hAngB,hMid,_,_⟩ := branchDiskCircleArc_cut_atAngles u q hq s t (-h) h hst hs'
    (neg_lt_self hh).le ht'
  have hMono (x y : TopCat.I) (hxy : x.down.val ≤ y.down.val) :
      coordinateIntervalPath s t x ≤ coordinateIntervalPath s t y := by
    change (t-s)*x.down.val+s ≤ (t-s)*y.down.val+s
    exact add_le_add (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hst.le)) le_rfl
  have hEarly (z : TopCat.I) : (affineTimePath 0 a ≫ p) z ∈ (L : Set X)ᶜ := by
    intro hz
    have hTime := (affineTimePath_between 0 a bot_le z).2
    have hVal := (abs_le.mp (hSupport (affineTimePath 0 a z) hz)).1
    have he := hMono (affineTimePath 0 a z) (ULift.up a) hTime
    rw [hAngA] at he
    linarith
  have hLate (z : TopCat.I) : (affineTimePath b 1 ≫ p) z ∈ (L : Set X)ᶜ := by
    intro hz
    have hTime := (affineTimePath_between b 1 le_top z).1
    have hVal := (abs_le.mp (hSupport (affineTimePath b 1 z) hz)).2
    have he := hMono (ULift.up b) (affineTimePath b 1 z) hTime
    rw [hAngB] at he
    linarith
  obtain ⟨l,hl₀,hl₁,hL⟩ := exists_branchDiskCircleArc_in_polar_strip u q hq P R hR
    hP U W e he (-h) h (neg_lt_neg hhR) hhR (neg_lt_self hh).le
  let f := j ≫ i
  have hL' : l ≫ f = branchDiskCircleArc u q hq (-h) h := hL
  have hL₀ : l 0 ∈ A := by
    change ¬ |(e.symm (l 0)).val.2| ≤ v
    rw [hl₀,abs_of_neg (neg_lt_zero.mpr hh)]
    simpa using (not_le.mpr hvh)
  have hL₁ : l 1 ∈ A := by
    change ¬ |(e.symm (l 1)).val.2| ≤ v
    rw [hl₁,abs_of_pos hh]
    exact not_le.mpr hvh
  have hLow : (e.symm (l 0)).val.2 < 0 := by rw [hl₀]; exact neg_lt_zero.mpr hh
  have hHigh : 0 < (e.symm (l 1)).val.2 := by rw [hl₁]; exact hh
  have fK : Set.MapsTo f A (L : Set X)ᶜ := by
    rintro x hx ⟨y,hy,hyx⟩
    exact hK hx ((Subtype.ext hyx) ▸ hy)
  have hSame : affineTimePath a b ≫ p = l ≫ f := hMid.trans hL'.symm
  have hM₀ : (affineTimePath a b ≫ p) 0 ∈ (L : Set X)ᶜ := by
    rw [hSame]
    exact fK hL₀
  have hM₁ : (affineTimePath a b ≫ p) 1 ∈ (L : Set X)ᶜ := by
    rw [hSame]
    exact fK hL₁
  have hClass := relativePathClass_eq_middle_edge (L : Set X)ᶜ p hp₀ hp₁ a b hab hEarly hLate hM₀ hM₁
  have hClipped : ChainRepresentatives.chainClass _ 1 (relativePathCycle
      (affineTimePath a b ≫ p) hM₀ hM₁) = ChainRepresentatives.chainClass _ 1
      (relativePathCycle (l ≫ f) (fK hL₀) (fK hL₁)) := by
    apply congrArg (ChainRepresentatives.chainClass _ 1)
    apply Subtype.ext
    change _ = (relativeScalarChainProjection ℚ X (L : Set X)ᶜ).f 1 (periodEdge (R := ℚ) (l ≫ f))
    change (relativeScalarChainProjection ℚ X (L : Set X)ᶜ).f 1
      (periodEdge (R := ℚ) (affineTimePath a b ≫ p)) = _
    rw [hSame]
  rw [hClass,hClipped]
  exact (compactSupportOpenStage_relativePath_evaluation X U W K α A hK fK l hL₀ hL₁).trans
    (hJump l hL₀ hL₁ hLow hHigh)

#print axioms compactSupportOpenStage_circleArc_eval
#print axioms circleArc_support_in_angularBand

end

end MumfordUpstream
