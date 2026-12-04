import MumfordUpstream.CubicAnalyticSimplePoleConeSections

/-! # Vanishing of the actual simple-pole velocity coefficients -/

namespace MumfordUpstream.CubicAmbientTopology

open TopologicalSpace
open MumfordUpstream.CubicProjectiveTopology
open CubicAnalyticRelativeCech CubicAnalyticRelativeEuler CubicAnalyticRelativeEulerCech
open OAI.AlgebraicGeometry.Comparison.Betti
open Laurent.SectorTo.Dolbeault SupportedCochains.Cech

noncomputable section

private theorem tuplePivot_mem {n : ℕ} (t : Fin n → Fin 5) (i : Fin n) :
    t i ∈ Finset.univ.image t := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem conePoint_pivot_ne_zero {s : Finset (Fin 5)} (j : Fin 5) (hj : j ∈ s)
    (x : CoordinateDomain false s) : (cubicConePoint x.val).2 j ≠ 0 := by
  apply (mem_laurentCoordinateDomain (punctures false s) x.val).mp x.property
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

private def velocityZeroCochain (b : Bool) (z : GloballyRepresentedPoleForms 4 1 ∅)
    (j : Option (Fin 5)) (d : ℤ) : relativeCochains (I := Fin 5) false d 0 :=
  fun t => weightedVelocitySection b false (t 0) (Finset.univ.image t) (tuplePivot_mem t 0) z j d

private theorem weightedVelocity_restrict (b : Bool) (z : GloballyRepresentedPoleForms 4 1 ∅)
    (j : Option (Fin 5)) (d : ℤ) {s t : Finset (Fin 5)} (h : s ⊆ t) (p : Fin 5) (hp : p ∈ s) :
    relativeSectionRestrict false d h (weightedVelocitySection b false p s hp z j d) =
      weightedVelocitySection b false p t (h hp) z j d := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rw [relativeSectionRestrict_apply]
  rfl

private theorem delete_zero_reference (t : Fin 2 → Fin 5) : supportCechDelete t (0 : Fin 2) 0 = t 1 := by
  have h : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = (1 : Fin 2) := by decide
  exact congrArg t h

private theorem delete_one_reference (t : Fin 2 → Fin 5) : supportCechDelete t (1 : Fin 2) 0 = t 0 := by
  have h : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) = (0 : Fin 2) := by decide
  exact congrArg t h

private theorem velocityZeroCochain_differential (b : Bool) (z : GloballyRepresentedPoleForms 4 1 ∅)
    (j : Option (Fin 5)) (d : ℤ) (t : Fin 2 → Fin 5) :
    relativeCechDifferential false d 0 (velocityZeroCochain b z j d) t =
      weightedVelocitySection b false (t 1) (Finset.univ.image t) (tuplePivot_mem t 1) z j d -
      weightedVelocitySection b false (t 0) (Finset.univ.image t) (tuplePivot_mem t 0) z j d := by
  rw [relativeCechDifferential, Fin.sum_univ_two]
  change ((-1 : ℤ) ^ (0 : ℕ)) • _ + ((-1 : ℤ) ^ (1 : ℕ)) • _ = _
  simp only [pow_zero, pow_one, velocityZeroCochain, weightedVelocity_restrict,
    delete_zero_reference, delete_one_reference]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let u := (weightedVelocitySection b false (t 1) (Finset.univ.image t) (tuplePivot_mem t 1) z j d).val.val x
  let v := (weightedVelocitySection b false (t 0) (Finset.univ.image t) (tuplePivot_mem t 0) z j d).val.val x
  change (1 : ℤ) • u + (-1 : ℤ) • v = u - v
  rw [one_zsmul, neg_one_zsmul, sub_eq_add_neg]

private theorem zeroCochain_ext {s : Finset (Fin 5)} {d : ℤ} {f g : FibreSections false s d}
    (h : ∀ x, f.val.val x = g.val.val x) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact h x

set_option maxHeartbeats 900000 in
private theorem baseVelocity_is_cycle (b : Bool) (z : GloballyRepresentedPoleForms 4 1 ∅) :
    ∀ t, relativeCechDifferential false (-2) 0 (velocityZeroCochain b z none (-2)) t = 0 := by
  intro t
  rw [velocityZeroCochain_differential]
  apply zeroCochain_ext
  intro x
  change (weightedVelocitySection b false (t 1) _ (tuplePivot_mem t 1) z none (-2)).val.val x -
    (weightedVelocitySection b false (t 0) _ (tuplePivot_mem t 0) z none (-2)).val.val x = 0
  rw [weightedVelocitySection_base, weightedVelocitySection_base]
  exact sub_eq_zero.mpr (globalSimplePoleVelocity_overlap b (t 0) (t 1) (cubicConePoint x.val)
    (conePoint_pivot_ne_zero (t 0) (tuplePivot_mem t 0) x)
    (conePoint_pivot_ne_zero (t 1) (tuplePivot_mem t 1) x) z).1

private def velocityRadialCorrection (b : Bool) (z : GloballyRepresentedPoleForms 4 1 ∅) :
    relativeCochains (I := Fin 5) false (-2) 1 := fun t =>
  -((coordinatePivotEquiv false (Finset.univ.image t) (-2) (t 1) (tuplePivot_mem t 1)).symm
    (weightedVelocitySection b false (t 0) (Finset.univ.image t) (tuplePivot_mem t 0) z (some (t 1)) (-2 + 1)))

set_option maxHeartbeats 1500000 in
private theorem fibreVelocity_is_cycle_mod_radial (b : Bool) (z : GloballyRepresentedPoleForms 4 1 ∅) (j : Fin 5) :
    relativeCechDifferential false (-1) 0 (velocityZeroCochain b z (some j) (-1)) =
      negativeEulerComponent false 1 j (velocityRadialCorrection b z) := by
  funext t
  rw [velocityZeroCochain_differential]
  apply zeroCochain_ext
  intro x
  change (weightedVelocitySection b false (t 1) _ (tuplePivot_mem t 1) z (some j) (-1)).val.val x -
    (weightedVelocitySection b false (t 0) _ (tuplePivot_mem t 0) z (some j) (-1)).val.val x =
    (coordinateMultiply false (Finset.univ.image t) (-2) j (velocityRadialCorrection b z t)).val.val x
  rw [coordinateMultiply_apply, weightedVelocitySection_fibre, weightedVelocitySection_fibre]
  have h := congrFun (globalSimplePoleVelocity_overlap b (t 0) (t 1) (cubicConePoint x.val)
    (conePoint_pivot_ne_zero (t 0) (tuplePivot_mem t 0) x)
    (conePoint_pivot_ne_zero (t 1) (tuplePivot_mem t 1) x) z).2 j
  change _ = _ - (_ / (cubicConePoint x.val).2 (t 1)) * (cubicConePoint x.val).2 j at h
  rw [h]
  have hc : (velocityRadialCorrection b z t).val.val x =
      -((x.val (some (t 1)))⁻¹ *
        (weightedVelocitySection b false (t 0) (Finset.univ.image t) (tuplePivot_mem t 0) z (some (t 1)) (-1)).val.val x) := by
    unfold velocityRadialCorrection
    change -(((coordinatePivotEquiv false (Finset.univ.image t) (-2) (t 1) _).symm
      (weightedVelocitySection b false (t 0) (Finset.univ.image t) (tuplePivot_mem t 0) z (some (t 1)) (-2 + 1))).val.val x) = _
    rw [coordinatePivotEquiv_symm_apply]
    rfl
  rw [hc, weightedVelocitySection_fibre]
  change _ - _ / x.val (some (t 1)) * x.val (some j) - _ = x.val (some j) * -(_ * _)
  rw [div_eq_mul_inv]
  ring

set_option maxHeartbeats 1000000 in
theorem baseVelocityZeroCochain_eq_zero (b : Bool) (z : GloballyRepresentedPoleForms 4 1 ∅) (t : Fin 1 → Fin 5) :
    velocityZeroCochain b z none (-2) t = 0 :=
  negativeRelativeCechZeroCocycle_zero false (by decide)
    (velocityZeroCochain b z none (-2)) (baseVelocity_is_cycle b z) t

set_option maxHeartbeats 1600000 in
theorem fibreVelocityZeroCochain_eq_zero (b : Bool) (z : GloballyRepresentedPoleForms 4 1 ∅)
    (j : Fin 5) (t : Fin 1 → Fin 5) :
    velocityZeroCochain b z (some j) (-1) t = 0 := by
  obtain ⟨w, hw⟩ := zeroEulerQuotientCocycle_radial (I := Fin 5) false (by decide)
    (fun j => velocityZeroCochain b z (some j) (-1)) (velocityRadialCorrection b z)
    (fibreVelocity_is_cycle_mod_radial b z)
  apply zeroCochain_ext
  intro x
  have hp := congrArg (fun u : relativeCochains (I := Fin 5) false (-1) 0 => (u t).val.val x) (hw (t 0))
  change (weightedVelocitySection b false (t 0) _ (tuplePivot_mem t 0) z (some (t 0)) (-1)).val.val x =
    (coordinateMultiply false (Finset.univ.image t) (-2) (t 0) (w t)).val.val x at hp
  rw [weightedVelocitySection_fibre, coordinateMultiply_apply] at hp
  have hzero : (w t).val.val x = 0 := by
    change ((-1 : ℂ) ^ (t 0).val * ((cubicConePoint x.val).2 (t 0))⁻¹) *
      (affineVelocity (t 0) ((globalSimplePoleVelocity b (t 0) z).val
        ⟨homogeneousChartLift (t 0) (cubicConePoint x.val), trivial⟩)).2 (t 0) =
        x.val (some (t 0)) * (w t).val.val x at hp
    rw [affineVelocity_at_pivot, mul_zero] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (conePoint_pivot_ne_zero (t 0) (tuplePivot_mem t 0) x)
  have hj := congrArg (fun u : relativeCochains (I := Fin 5) false (-1) 0 => (u t).val.val x) (hw j)
  change (velocityZeroCochain b z (some j) (-1) t).val.val x =
    (coordinateMultiply false (Finset.univ.image t) (-2) j (w t)).val.val x at hj
  rw [coordinateMultiply_apply, hzero, mul_zero] at hj
  exact hj

set_option maxHeartbeats 2050000 in
/-- The velocity field of every actual global simple-pole numerator
vanishes at every point of every affine projective chart. -/
theorem globalSimplePoleVelocity_zero (b : Bool) (p : Fin 5) (z : GloballyRepresentedPoleForms 4 1 ∅)
    (y : AmbientModel) : (globalSimplePoleVelocity b p z).val ⟨y, trivial⟩ = 0 := by
  obtain ⟨x, hx, hy⟩ := homogeneousChartLift_exists p y
  let X : CubicCone := fun j => j.elim x.1 x.2
  have hX : cubicConePoint X = x := Prod.ext rfl rfl
  let t : Fin 1 → Fin 5 := fun _ => p
  let s := Finset.univ.image t
  have hD : X ∈ CoordinateDomain false s := by
    apply (mem_laurentCoordinateDomain (punctures false s) X).mpr
    intro j hj
    have hj' : j ∈ s.image Option.some := by simpa [punctures] using hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
    have e : q = p := hi.symm
    subst q
    change x.2 p ≠ 0
    rw [hx]
    exact one_ne_zero
  let X' : CoordinateDomain false s := ⟨X, hD⟩
  let v := (globalSimplePoleVelocity b p z).val ⟨y, trivial⟩
  have hs : (-1 : ℂ) ^ p.val ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hbase : (affineVelocity p v).1 = 0 := by
    have h := congrArg (fun g : FibreSections false s (-2) => g.val.val X') (baseVelocityZeroCochain_eq_zero b z t)
    change (weightedVelocitySection b false p s (tuplePivot_mem t 0) z none (-2)).val.val X' = 0 at h
    rw [weightedVelocitySection_base] at h
    change simplePoleBaseCoefficient p (cubicConePoint X)
      ((globalSimplePoleVelocity b p z).val ⟨homogeneousChartLift p (cubicConePoint X), trivial⟩) = 0 at h
    rw [hX, hy] at h
    have h' : (-1 : ℂ) ^ p.val * (affineVelocity p v).1 = 0 := by
      simpa [simplePoleBaseCoefficient, hx] using h
    exact (mul_eq_zero.mp h').resolve_left hs
  have hfibre : (affineVelocity p v).2 = 0 := by
    funext j
    have h := congrArg (fun g : FibreSections false s (-1) => g.val.val X') (fibreVelocityZeroCochain_eq_zero b z j t)
    change (weightedVelocitySection b false p s (tuplePivot_mem t 0) z (some j) (-1)).val.val X' = 0 at h
    rw [weightedVelocitySection_fibre] at h
    change simplePoleFibreCoefficient p (cubicConePoint X)
      ((globalSimplePoleVelocity b p z).val ⟨homogeneousChartLift p (cubicConePoint X), trivial⟩) j = 0 at h
    rw [hX, hy] at h
    have h' : (-1 : ℂ) ^ p.val * (affineVelocity p v).2 j = 0 := by
      simpa [simplePoleFibreCoefficient, hx, Pi.smul_apply, smul_eq_mul] using h
    exact (mul_eq_zero.mp h').resolve_left hs
  have hv : affineVelocity p v = 0 := Prod.ext hbase hfibre
  change v = 0
  apply (modelToPatch p).injective
  rw [← patchCoordinateExtraction_affineVelocity, hv, map_zero, map_zero]

#print axioms baseVelocityZeroCochain_eq_zero
#print axioms fibreVelocityZeroCochain_eq_zero
#print axioms globalSimplePoleVelocity_zero

end

end MumfordUpstream.CubicAmbientTopology
