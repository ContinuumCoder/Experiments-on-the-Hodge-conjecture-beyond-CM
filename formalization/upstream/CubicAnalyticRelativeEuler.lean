import MumfordUpstream.CubicAnalyticRelativeCech
import MumfordUpstream.CubicAnalyticRelativeFrame

/-! # The relative analytic Euler map in homogeneous coordinates -/

namespace MumfordUpstream.CubicAnalyticRelativeEuler

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open Laurent.SectorTo.Dolbeault
open CubicAnalyticRelativeLaurent CubicAnalyticRelativeCech CubicAnalyticRelativeFrame

noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I]

abbrev FibreSections (b : Bool) (s : Finset I) (d : ℤ) :=
  ↥(relativeConeSections (fibreIndices I) (punctures b s) d)

abbrev CoordinateDomain (b : Bool) (s : Finset I) := laurentCoordinateDomain (punctures b s)

private theorem mem_fibreIndices (i : I) : some i ∈ fibreIndices I :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem mem_punctures (b : Bool) {s : Finset I} {p : I} (hp : p ∈ s) :
    some p ∈ punctures b s :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

private abbrev extSection (b : Bool) (s : Finset I) (d : ℤ) (g : FibreSections b s d) :=
  Laurent.FiberVanishing.Dolbeault.holomorphicFunctionExtension (CoordinateDomain b s) g.val

private theorem extSection_apply (b : Bool) (s : Finset I) (d : ℤ) (g : FibreSections b s d)
    (x : CoordinateDomain b s) : extSection b s d g x.val = g.val.val x :=
  Holomorphic.CoefficientMem.openCoefficientExtension_apply _ g.val.val x

private def coordinateMultiplyFun (b : Bool) (s : Finset I) (d : ℤ) (i : I) (g : FibreSections b s d) :
    Hol (CoordinateDomain b s) :=
  PolynomialHolomorphicSections.AnalyticLocal.functionSectionOfDifferentiable (CoordinateDomain b s)
    (fun x => x (some i) * extSection b s d g x)
    (by
      have hi : Differentiable ℂ (fun x : Option I → ℂ => x (some i)) := differentiable_apply _
      have hg := Laurent.FiberVanishing.Dolbeault.holomorphicFunctionExtension_differentiable (CoordinateDomain b s) g.val
      exact hi.differentiableOn.mul hg)

private theorem coordinateMultiplyFun_apply (b : Bool) (s : Finset I) (d : ℤ) (i : I)
    (g : FibreSections b s d) (x : CoordinateDomain b s) :
    (coordinateMultiplyFun b s d i g).val x = x.val (some i) * g.val.val x :=
  congrArg (x.val (some i) * ·) (extSection_apply b s d g x)

def coordinateMultiply (b : Bool) (s : Finset I) (d : ℤ) (i : I) :
    FibreSections b s d →ₗ[ℂ] FibreSections b s (d + 1) where
  toFun g := ⟨coordinateMultiplyFun b s d i g, fun c hc x => by
    rw [coordinateMultiplyFun_apply, coordinateMultiplyFun_apply, g.property c hc x]
    simp only [fibreScale, ite_eq_left (mem_fibreIndices i), zpow_add₀ hc, zpow_one]
    ring⟩
  map_add' g k := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (coordinateMultiplyFun b s d i (g + k)).val x =
      (coordinateMultiplyFun b s d i g).val x + (coordinateMultiplyFun b s d i k).val x
    simp only [coordinateMultiplyFun_apply]
    exact mul_add _ _ _
  map_smul' c g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (coordinateMultiplyFun b s d i (c • g)).val x =
      c * (coordinateMultiplyFun b s d i g).val x
    simp only [coordinateMultiplyFun_apply]
    change x.val (some i) * (c * g.val.val x) = c * (x.val (some i) * g.val.val x)
    ring

theorem coordinateMultiply_apply (b : Bool) (s : Finset I) (d : ℤ) (i : I)
    (g : FibreSections b s d) (x : CoordinateDomain b s) :
    (coordinateMultiply b s d i g).val.val x = x.val (some i) * g.val.val x :=
  coordinateMultiplyFun_apply b s d i g x

private def coordinateDivideFun (b : Bool) (s : Finset I) (d : ℤ) (p : I) (hp : p ∈ s)
    (g : FibreSections b s (d + 1)) : Hol (CoordinateDomain b s) :=
  PolynomialHolomorphicSections.AnalyticLocal.functionSectionOfDifferentiable (CoordinateDomain b s)
    (fun x => (x (some p)) ^ (-1 : ℤ) * extSection b s (d + 1) g x)
    (by
      have hi : DifferentiableOn ℂ (fun x : Option I → ℂ => x (some p)) (CoordinateDomain b s) :=
        (differentiable_apply _).differentiableOn
      have hh := hi.zpow (m := (-1 : ℤ)) (Or.inl (fun x hx =>
        (mem_laurentCoordinateDomain (punctures b s) x).mp hx _ (mem_punctures b hp)))
      have hg := Laurent.FiberVanishing.Dolbeault.holomorphicFunctionExtension_differentiable (CoordinateDomain b s) g.val
      exact hh.mul hg)

private theorem coordinateDivideFun_apply (b : Bool) (s : Finset I) (d : ℤ) (p : I) (hp : p ∈ s)
    (g : FibreSections b s (d + 1)) (x : CoordinateDomain b s) :
    (coordinateDivideFun b s d p hp g).val x = (x.val (some p)) ^ (-1 : ℤ) * g.val.val x :=
  congrArg ((x.val (some p)) ^ (-1 : ℤ) * ·) (extSection_apply b s (d + 1) g x)

private def coordinateDivide (b : Bool) (s : Finset I) (d : ℤ) (p : I) (hp : p ∈ s)
    (g : FibreSections b s (d + 1)) : FibreSections b s d :=
  ⟨coordinateDivideFun b s d p hp g, fun c hc x => by
    rw [coordinateDivideFun_apply, coordinateDivideFun_apply, g.property c hc x]
    simp only [fibreScale, ite_eq_left (mem_fibreIndices p), mul_zpow]
    calc
      c ^ (-1 : ℤ) * x.val (some p) ^ (-1 : ℤ) * (c ^ (d + 1) * g.val.val x) =
          (c ^ (-1 : ℤ) * c ^ (d + 1)) * (x.val (some p) ^ (-1 : ℤ) * g.val.val x) := by ring
      _ = c ^ d * (x.val (some p) ^ (-1 : ℤ) * g.val.val x) := by
        rw [← zpow_add₀ hc]
        congr 2
        omega⟩

/-- Multiplication by the pivot is an isomorphism over every nonvanishing
coordinate intersection. -/
def coordinatePivotEquiv (b : Bool) (s : Finset I) (d : ℤ) (p : I) (hp : p ∈ s) :
    FibreSections b s d ≃ₗ[ℂ] FibreSections b s (d + 1) :=
  LinearEquiv.ofLinear (coordinateMultiply b s d p)
    { toFun := coordinateDivide b s d p hp
      map_add' := by
        intro f g
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change (coordinateDivideFun b s d p hp (f + g)).val x =
          (coordinateDivideFun b s d p hp f).val x + (coordinateDivideFun b s d p hp g).val x
        simp only [coordinateDivideFun_apply]
        exact mul_add _ _ _
      map_smul' := by
        intro c f
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change (coordinateDivideFun b s d p hp (c • f)).val x =
          c * (coordinateDivideFun b s d p hp f).val x
        simp only [coordinateDivideFun_apply]
        change x.val (some p) ^ (-1 : ℤ) * (c * f.val.val x) =
          c * (x.val (some p) ^ (-1 : ℤ) * f.val.val x)
        ring } (by
      ext f x
      change (coordinateMultiplyFun b s d p (coordinateDivide b s d p hp f)).val x = f.val.val x
      rw [coordinateMultiplyFun_apply,
        show (coordinateDivide b s d p hp f).val.val x = _ from coordinateDivideFun_apply b s d p hp f x,
        zpow_neg, zpow_one, ← mul_assoc, mul_inv_cancel₀ ((mem_laurentCoordinateDomain (punctures b s) x.val).mp x.property _ (mem_punctures b hp)),
        one_mul]) (by
      ext f x
      change (coordinateDivideFun b s d p hp (coordinateMultiply b s d p f)).val x = f.val.val x
      rw [coordinateDivideFun_apply,
        show (coordinateMultiply b s d p f).val.val x = _ from coordinateMultiplyFun_apply b s d p f x,
        zpow_neg, zpow_one, ← mul_assoc, inv_mul_cancel₀ ((mem_laurentCoordinateDomain (punctures b s) x.val).mp x.property _ (mem_punctures b hp)),
        one_mul])

theorem coordinatePivotEquiv_symm_apply (b : Bool) (s : Finset I) (d : ℤ) (p : I) (hp : p ∈ s)
    (g : FibreSections b s (d + 1)) (x : CoordinateDomain b s) :
    ((coordinatePivotEquiv b s d p hp).symm g).val.val x = (x.val (some p))⁻¹ * g.val.val x := by
  change (coordinateDivideFun b s d p hp g).val x = _
  rw [coordinateDivideFun_apply, zpow_neg, zpow_one]

/-- On the ordinary and punctured base, the analytic Euler inclusion is
the radial vector of the actual homogeneous coordinates. -/
def relativeAnalyticEulerMap (b : Bool) (s : Finset I) (d : ℤ) :
    FibreSections b s d →ₗ[ℂ] (I → FibreSections b s (d + 1)) :=
  LinearMap.pi fun i => coordinateMultiply b s d i

theorem relativeAnalyticEulerMap_injective (b : Bool) (s : Finset I) (d : ℤ) (p : I) (hp : p ∈ s) :
    Function.Injective (relativeAnalyticEulerMap b s d) := by
  intro f g h
  apply (coordinatePivotEquiv b s d p hp).injective
  exact congrFun h p

def radialChartProjection (b : Bool) (s : Finset I) (d : ℤ) (p : I) (hp : p ∈ s) :
    (I → FibreSections b s (d + 1)) →ₗ[ℂ] (NormalizedIndex p → FibreSections b s (d + 1)) where
  toFun v q := v q.val - coordinateMultiply b s d q.val ((coordinatePivotEquiv b s d p hp).symm (v p))
  map_add' v w := by
    funext q
    let e := (coordinatePivotEquiv b s d p hp).symm
    let m := coordinateMultiply b s d q.val
    change (v q.val + w q.val) - m (e (v p + w p)) = (v q.val - m (e (v p))) + (w q.val - m (e (w p)))
    rw [e.map_add, m.map_add]
    exact add_sub_add_comm (v q.val) (w q.val) (m (e (v p))) (m (e (w p)))
  map_smul' c v := by
    funext q
    let e := (coordinatePivotEquiv b s d p hp).symm
    let m := coordinateMultiply b s d q.val
    change c • v q.val - m (e (c • v p)) = c • (v q.val - m (e (v p)))
    rw [e.map_smul, m.map_smul]
    exact (smul_sub c (v q.val) (m (e (v p)))).symm

theorem radialChartProjection_apply (b : Bool) (s : Finset I) (d : ℤ)
    (p : I) (hp : p ∈ s) (v : I → FibreSections b s (d + 1)) (q : NormalizedIndex p) :
    radialChartProjection b s d p hp v q =
      v q.val - coordinateMultiply b s d q.val ((coordinatePivotEquiv b s d p hp).symm (v p)) := rfl

/-- On an intersection with pivot (p), a radial class has a unique
representative whose (p)-coordinate vanishes. -/
theorem radialChartProjection_exact (b : Bool) (s : Finset I) (d : ℤ)
    (p : I) (hp : p ∈ s) :
    LinearMap.range (relativeAnalyticEulerMap b s d) = LinearMap.ker (radialChartProjection b s d p hp) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext q
    rw [radialChartProjection_apply]
    change coordinateMultiply b s d q.val g -
      coordinateMultiply b s d q.val ((coordinatePivotEquiv b s d p hp).symm
        ((coordinatePivotEquiv b s d p hp) g)) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact sub_self (coordinateMultiply b s d q.val g)
  · intro v hv
    refine ⟨(coordinatePivotEquiv b s d p hp).symm (v p), ?_⟩
    funext q
    by_cases h : q = p
    · subst q
      exact (coordinatePivotEquiv b s d p hp).apply_symm_apply (v p)
    · have hq := congrFun (LinearMap.mem_ker.mp hv) ⟨q, h⟩
      rw [radialChartProjection_apply] at hq
      apply Subtype.ext
      apply Subtype.ext
      funext x
      have hvx := congrArg (fun t : FibreSections b s (d + 1) => t.val.val x) hq
      change (v q).val.val x -
        (coordinateMultiply b s d q ((coordinatePivotEquiv b s d p hp).symm (v p))).val.val x = 0 at hvx
      exact (sub_eq_zero.mp hvx).symm

theorem radialChartProjection_surjective (b : Bool) (s : Finset I) (d : ℤ) (p : I) (hp : p ∈ s) :
    Function.Surjective (radialChartProjection b s d p hp) := by
  intro v
  let w (q : I) : FibreSections b s (d + 1) := if h : q = p then 0 else v ⟨q, h⟩
  refine ⟨w, ?_⟩
  funext q
  rw [radialChartProjection_apply]
  have hwp : w p = 0 := dif_pos rfl
  have hwq : w q.val = v q := dif_neg q.property
  rw [hwp, hwq, (coordinatePivotEquiv b s d p hp).symm.map_zero, (coordinateMultiply b s d q.val).map_zero]
  exact sub_zero (v q)

theorem coordinateMultiply_restrict (b : Bool) {s t : Finset I} (h : s ⊆ t) (d : ℤ)
    (i : I) (f : FibreSections b s d) :
    coordinateMultiply b t d i (relativeSectionRestrict b d h f) =
      relativeSectionRestrict b (d + 1) h (coordinateMultiply b s d i f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let y : CoordinateDomain b s :=
    ⟨x.val, (mem_laurentCoordinateDomain (punctures b s) x.val).mpr (fun q hq => by
      apply (mem_laurentCoordinateDomain (punctures b t) x.val).mp x.property q
      exact Finset.union_subset_union_right (Finset.image_mono Option.some h) hq)⟩
  change (coordinateMultiplyFun b t d i (relativeSectionRestrict b d h f)).val x =
    (coordinateMultiplyFun b s d i f).val y
  rw [coordinateMultiplyFun_apply, coordinateMultiplyFun_apply]
  rfl

def eulerCochainComponent (b : Bool) (d : ℤ) (q : ℕ) (i : I)
    (z : relativeCochains (I := I) b d q) :
    relativeCochains (I := I) b (d + 1) q :=
  fun t => coordinateMultiply b (Finset.univ.image t) d i (z t)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
theorem eulerCochainComponent_differential (b : Bool) (d : ℤ) (q : ℕ) (i : I)
    (z : relativeCochains (I := I) b d q) :
    relativeCechDifferential b (d + 1) q (eulerCochainComponent b d q i z) =
      eulerCochainComponent b d (q + 1) i (relativeCechDifferential b d q z) := by
  funext t
  let m := coordinateMultiply b (Finset.univ.image t) d i
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      relativeSectionRestrict b (d + 1) (SupportedCochains.Cech.supportCechDelete_range_subset t k)
        (eulerCochainComponent b d q i z (SupportedCochains.Cech.supportCechDelete t k))) =
    m (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      relativeSectionRestrict b d (SupportedCochains.Cech.supportCechDelete_range_subset t k)
        (z (SupportedCochains.Cech.supportCechDelete t k)))
  rw [map_sum m]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul m]
  exact congrArg (fun u : FibreSections b (Finset.univ.image t) (d + 1) => ((-1 : ℤ) ^ k.val) • u)
    (coordinateMultiply_restrict b (SupportedCochains.Cech.supportCechDelete_range_subset t k) d i
      (z (SupportedCochains.Cech.supportCechDelete t k))).symm

#print axioms coordinatePivotEquiv
#print axioms relativeAnalyticEulerMap_injective
#print axioms radialChartProjection_exact
#print axioms radialChartProjection_surjective
#print axioms eulerCochainComponent_differential

end

end MumfordUpstream.CubicAnalyticRelativeEuler
