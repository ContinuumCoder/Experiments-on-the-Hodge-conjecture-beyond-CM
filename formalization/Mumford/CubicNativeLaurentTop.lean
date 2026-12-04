import Mumford.CubicToricNativeLogFour
import Mumford.CubicToricNativeLaurent

/-! In degree five the Newton support condition is the regularity of
the native volume form in the mixed logarithmic frame. -/

namespace Mumford.Cubic.Toric

open KaehlerDifferential Module Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 4500000

private abbrev T (a : Fin 29) := NewtonChartTorus a

def topWedgeIndex : Set.powersetCard (Fin 5) 5 := ⟨Finset.univ,by simp⟩

theorem eq_topWedgeIndex (s : Set.powersetCard (Fin 5) 5) : s = topWedgeIndex :=
  Subtype.ext (Finset.eq_univ_of_card s.val (by simp [Set.powersetCard.card_eq s]))

private def identityOrderEmbedding : Fin 5 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono id strictMono_id

theorem topWedgeIndex_embedding :
    Set.powersetCard.ofFinEmbEquiv.symm topWedgeIndex = identityOrderEmbedding := by
  apply Set.powersetCard.ofFinEmbEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext j
  change j ∈ (Finset.univ : Finset (Fin 5)) ↔
    j ∈ Set.powersetCard.ofFinEmbEquiv identityOrderEmbedding
  apply iff_of_true (Finset.mem_univ j)
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨j,rfl⟩

def originalTorusVolume (a : Fin 29) : ⋀[T a]^5 Ω[T a⁄ℂ] :=
  exteriorPower.ιMulti (T a) 5 (fun j => unitLogDifferential (K := ℂ) (monomialCoordinateUnit a j))

theorem originalTorusVolume_repr (a : Fin 29) :
    ((torusLogKaehlerBasis a).exteriorPower 5).repr (originalTorusVolume a) topWedgeIndex =
      algebraMap ℂ (T a) (complexChartMatrix a).det := by
  unfold originalTorusVolume
  rw [exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti,
    topWedgeIndex_embedding, ← Matrix.det_transpose, RingHom.map_det]
  congr 1
  ext i j
  change (torusLogKaehlerBasis a).coord i
      (unitLogDifferential (K := ℂ) (monomialCoordinateUnit a j)) =
    algebraMap ℂ (T a) (complexChartMatrix a i j)
  rw [native_monomialLogDifferential_coord]
  change _ = algebraMap ℂ (T a) (((ray ((chart a).point i) j : ℕ) : ℤ) : ℂ)
  rw [Int.cast_natCast,map_natCast]

def nativeMixedTopBasis (a : Fin 29) (E : Finset (Fin 5)) :
    Basis (Set.powersetCard (Fin 5) 5) (T a) (⋀[T a]^5 Ω[T a⁄ℂ]) :=
  etalePolynomialMixedWedgeBasis E (fun j _ => newtonTorus_coordinate_isUnit a j) 5

private def outsideTopOffset (E : Finset (Fin 5)) (j : Fin 5) : ℤ :=
  if j ∉ E then -1 else 0

private theorem torusTopBasis_mixed (a : Fin 29) (E : Finset (Fin 5)) :
    (torusLogKaehlerBasis a).exteriorPower 5 topWedgeIndex =
      torusLaurentMonomial a (outsideTopOffset E) • nativeMixedTopBasis a E topWedgeIndex := by
  rw [torusBasis_mixed a E]
  unfold nativeMixedTopBasis etalePolynomialMixedWedgeBasis
  simp only [exteriorPower.basis_apply,exteriorPower.ιMulti_family,topWedgeIndex_embedding]
  let b := (etalePolynomialKaehlerBasis (K := ℂ) (A := T a)).unitsSMul
    (etalePolynomialLogScale E (fun j _ => newtonTorus_coordinate_isUnit a j))
  have hArg : ⇑(b.unitsSMul (outsideBoundaryScale a E)) ∘ ⇑identityOrderEmbedding =
      fun j => (outsideBoundaryScale a E j).val • b j := by
    funext j
    rw [Function.comp_apply,Basis.unitsSMul_apply]
    rfl
  rw [hArg,AlternatingMap.map_smul_univ]
  congr 1
  unfold torusLaurentMonomial
  change _ = Units.coeHom _ (∏ j, torusCoordinateUnit a j ^ outsideTopOffset E j)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j ∈ E <;> simp [outsideBoundaryScale,outsideTopOffset,h]

private theorem originalTorusVolume_mixedRepr (a : Fin 29) (E : Finset (Fin 5)) :
    (nativeMixedTopBasis a E).repr (originalTorusVolume a) topWedgeIndex =
      algebraMap ℂ (T a) (complexChartMatrix a).det * torusLaurentMonomial a (outsideTopOffset E) := by
  let b := (torusLogKaehlerBasis a).exteriorPower 5
  have h : originalTorusVolume a = algebraMap ℂ (T a) (complexChartMatrix a).det • b topWedgeIndex := by
    rw [← b.sum_repr (originalTorusVolume a),Finset.sum_eq_single topWedgeIndex]
    · rw [show b.repr (originalTorusVolume a) topWedgeIndex = _ from originalTorusVolume_repr a]
    · intro j _ hj
      exact False.elim (hj (eq_topWedgeIndex j))
    · simp
  rw [h,show b topWedgeIndex = _ from torusTopBasis_mixed a E,smul_smul]
  simp

private theorem complexChartMatrix_det_ne_zero (a : Fin 29) : (complexChartMatrix a).det ≠ 0 := by
  have h := congrArg Matrix.det (complexChartInverse_mul a)
  rw [det_mul,det_one] at h
  exact fun hz => (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [hz] using h)

theorem originalLaurentTop_bijective (a : Fin 29) :
    Function.Bijective (fun g : LaurentRing => nativeLaurentTorusEquiv a g • originalTorusVolume a) := by
  let b := (torusLogKaehlerBasis a).exteriorPower 5
  let c := (complexChartMatrix a).det
  have hc : c ≠ 0 := complexChartMatrix_det_ne_zero a
  have hunit : algebraMap ℂ (T a) c * algebraMap ℂ (T a) c⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hc,map_one]
  have hEval (g : LaurentRing) :
      b.repr (nativeLaurentTorusEquiv a g • originalTorusVolume a) topWedgeIndex =
        nativeLaurentTorusEquiv a g * algebraMap ℂ (T a) c := by
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact congrArg (fun v => nativeLaurentTorusEquiv a g * v) (originalTorusVolume_repr a)
  constructor
  · intro g h he
    have hG := congrArg (fun w => b.repr w topWedgeIndex) he
    rw [hEval,hEval] at hG
    apply (nativeLaurentTorusEquiv a).injective
    have hG' := congrArg (fun w : T a => w * algebraMap ℂ (T a) c⁻¹) hG
    change (nativeLaurentTorusEquiv a g * algebraMap ℂ (T a) c) * algebraMap ℂ (T a) c⁻¹ =
      (nativeLaurentTorusEquiv a h * algebraMap ℂ (T a) c) * algebraMap ℂ (T a) c⁻¹ at hG'
    simpa only [mul_assoc,hunit,mul_one] using hG'
  · intro w
    let g := (nativeLaurentTorusEquiv a).symm (algebraMap ℂ (T a) c⁻¹ * b.repr w topWedgeIndex)
    refine ⟨g,b.repr.injective ?_⟩
    ext j
    rw [eq_topWedgeIndex j]
    rw [hEval]
    change (nativeLaurentTorusEquiv a) ((nativeLaurentTorusEquiv a).symm _) * _ = _
    rw [RingEquiv.apply_symm_apply,mul_right_comm,mul_comm (algebraMap ℂ (T a) c⁻¹),hunit,one_mul]

theorem originalLaurentTop_zeroPole_iff (a : Fin 29) (g : LaurentRing) :
    nativeLaurentTorusEquiv a g • originalTorusVolume a ∈
      Submodule.span (MvPolynomial (Fin 5) ℂ) (Set.range (nativeMixedTopBasis a (chartBoundaryIndices a))) ↔
    ∀ u ∈ g.coeff.support, ∀ j,
      zeroPoleThreshold 5 ((chart a).point j) ≤ characterPairing u ((chart a).point j) := by
  let E := chartBoundaryIndices a
  let v := chartCharacterOfPowers a (outsideTopOffset E)
  let c := AddMonoidAlgebra.single v (complexChartMatrix a).det * g
  rw [mem_frameLattice_iff]
  have hRepr :
      (∀ j, (nativeMixedTopBasis a E).repr (nativeLaurentTorusEquiv a g • originalTorusVolume a) j ∈
        Set.range (algebraMap (MvPolynomial (Fin 5) ℂ) (T a))) ↔
      nativeLaurentTorusEquiv a c ∈ Set.range (algebraMap (MvPolynomial (Fin 5) ℂ) (T a)) := by
    have hTop : (nativeMixedTopBasis a E).repr (nativeLaurentTorusEquiv a g • originalTorusVolume a) topWedgeIndex =
        nativeLaurentTorusEquiv a c := by
      have hSingle : AddMonoidAlgebra.single v (complexChartMatrix a).det =
          AddMonoidAlgebra.single 0 (complexChartMatrix a).det * AddMonoidAlgebra.single v 1 := by
        rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
      change _ = nativeLaurentTorusEquiv a (AddMonoidAlgebra.single v (complexChartMatrix a).det * g)
      rw [hSingle,map_mul,map_mul,nativeLaurentTorusEquiv_single_zero,nativeLaurentTorusEquiv_single_one,
        show chartCharacterPowers a v = outsideTopOffset E from chartCharacterPowers_characterOfPowers a _,
        map_smul,Finsupp.smul_apply,originalTorusVolume_mixedRepr,smul_eq_mul,mul_comm]
    exact ⟨fun h => hTop ▸ h topWedgeIndex,fun h j => eq_topWedgeIndex j ▸ hTop.symm ▸ h⟩
  rw [hRepr,nativeLaurentTorusEquiv_mem_polynomial_iff]
  have hSupp (u : LatticeCharacter) : v+u ∈ c.coeff.support ↔ u ∈ g.coeff.support := by
    simp only [c,Finsupp.mem_support_iff,AddMonoidAlgebra.coeff_single_mul_add,mul_ne_zero_iff]
    exact and_iff_right (complexChartMatrix_det_ne_zero a)
  have hBound (u : LatticeCharacter) (j : Fin 5) : 0 ≤ chartCharacterPowers a (v+u) j ↔
      zeroPoleThreshold 5 ((chart a).point j) ≤ characterPairing u ((chart a).point j) := by
    have hp : chartCharacterPowers a (v+u) j = outsideTopOffset E j + characterPairing u ((chart a).point j) := by
      change (chartMatrix a *ᵥ (v+u)) j = _
      rw [mulVec_add,Pi.add_apply, ← chartCharacterPowers_eq_pairing]
      change chartCharacterPowers a v j + chartCharacterPowers a u j = _
      rw [show chartCharacterPowers a v = outsideTopOffset E from chartCharacterPowers_characterOfPowers a _]
    rw [hp,zeroPoleTopFrame_threshold]
    have h : j ∉ E ↔ ((chart a).point j).val < 5 := by simp [E,chartBoundaryIndices]
    by_cases hj : j ∉ E
    · simp [outsideTopOffset,hj,h.mp hj] <;> omega
    · have hr : ¬ ((chart a).point j).val < 5 := fun hk => hj (h.mpr hk)
      simp [outsideTopOffset,hj,hr]
  constructor
  · intro h u hu j
    exact (hBound u j).mp (h (v+u) ((hSupp u).mpr hu) j)
  · intro h w hw j
    let u := w-v
    have he : v+u = w := by simp [u,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
    rw [← he] at hw ⊢
    exact (hBound u j).mpr (h u ((hSupp u).mp hw) j)

theorem originalLaurentTop_face_range_iff (a : Fin 29) (S : NewtonFace) (hS : S ≤ maximalFace a)
    (g : LaurentRing) :
    (∀ s, (nativeMixedTopBasis a (chartBoundaryIndices a)).repr
      (nativeLaurentTorusEquiv a g • originalTorusVolume a) s ∈ Set.range (nativeFaceToTorus a S)) ↔
      ∀ u ∈ g.coeff.support, ∀ p ∈ S.val, zeroPoleThreshold 5 p ≤ characterPairing u p := by
  let E := chartBoundaryIndices a
  let v := chartCharacterOfPowers a (outsideTopOffset E)
  let c := AddMonoidAlgebra.single v (complexChartMatrix a).det * g
  have hRepr :
      (∀ j, (nativeMixedTopBasis a E).repr (nativeLaurentTorusEquiv a g • originalTorusVolume a) j ∈
        Set.range (nativeFaceToTorus a S)) ↔
      nativeLaurentTorusEquiv a c ∈ Set.range (nativeFaceToTorus a S) := by
    have hTop : (nativeMixedTopBasis a E).repr (nativeLaurentTorusEquiv a g • originalTorusVolume a) topWedgeIndex =
        nativeLaurentTorusEquiv a c := by
      have hSingle : AddMonoidAlgebra.single v (complexChartMatrix a).det =
          AddMonoidAlgebra.single 0 (complexChartMatrix a).det * AddMonoidAlgebra.single v 1 := by
        rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one]
      change _ = nativeLaurentTorusEquiv a (AddMonoidAlgebra.single v (complexChartMatrix a).det * g)
      rw [hSingle,map_mul,map_mul,nativeLaurentTorusEquiv_single_zero,nativeLaurentTorusEquiv_single_one,
        show chartCharacterPowers a v = outsideTopOffset E from chartCharacterPowers_characterOfPowers a _,
        map_smul,Finsupp.smul_apply,originalTorusVolume_mixedRepr,smul_eq_mul,mul_comm]
    exact ⟨fun h => hTop ▸ h topWedgeIndex,fun h j => eq_topWedgeIndex j ▸ hTop.symm ▸ h⟩
  rw [hRepr,nativeFaceToTorus_mem_range_iff]
  have hSupp (u : LatticeCharacter) : v+u ∈ c.coeff.support ↔ u ∈ g.coeff.support := by
    simp only [c,Finsupp.mem_support_iff,AddMonoidAlgebra.coeff_single_mul_add,mul_ne_zero_iff]
    exact and_iff_right (complexChartMatrix_det_ne_zero a)
  have hBound (u : LatticeCharacter) (j : Fin 5) :
      0 ≤ characterPairing (v+u) ((chart a).point j) ↔
        zeroPoleThreshold 5 ((chart a).point j) ≤ characterPairing u ((chart a).point j) := by
    rw [characterPairing_add, ← chartCharacterPowers_eq_pairing a v,
      show chartCharacterPowers a v = outsideTopOffset E from chartCharacterPowers_characterOfPowers a _,
      zeroPoleTopFrame_threshold]
    have h : j ∉ E ↔ ((chart a).point j).val < 5 := by simp [E,chartBoundaryIndices]
    by_cases hj : j ∉ E
    · simp [outsideTopOffset,hj,h.mp hj] <;> omega
    · have hr : ¬ ((chart a).point j).val < 5 := fun hk => hj (h.mpr hk)
      simp [outsideTopOffset,hj,hr]
  constructor
  · intro h u hu p hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hS hp)
    exact (hBound u j).mp (h (v+u) ((hSupp u).mpr hu) _ hp)
  · intro h w hw p hp
    let u := w-v
    have he : v+u = w := by simp [u,sub_eq_add_neg,add_left_comm]
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hS hp)
    rw [← he] at hw ⊢
    exact (hBound u j).mpr (h u ((hSupp u).mp hw) _ hp)

#print axioms originalLaurentTop_zeroPole_iff
#print axioms originalLaurentTop_bijective
#print axioms originalLaurentTop_face_range_iff

end
end Mumford.Cubic.Toric
