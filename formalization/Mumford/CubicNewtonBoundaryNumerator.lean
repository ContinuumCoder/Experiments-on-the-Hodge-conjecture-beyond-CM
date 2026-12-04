import Mumford.CubicNativeNewtonFourSections
import Mumford.CubicNativeNewtonTopSections
import Mumford.CubicLogFrameRestriction

/-! Clearing the exceptional denominator identifies intrinsic
four- and five-form numerators with native Newton coefficient forms. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry MvPolynomial Module KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev T (a : Fin 29) := NewtonChartTorus a

def boundaryTorusUnit (a : Fin 29) (E : Finset (Fin 5)) : (T a)ˣ :=
  ∏ j ∈ E, torusCoordinateUnit a j

theorem boundaryTorusUnit_val (a : Fin 29) (E : Finset (Fin 5)) :
    (boundaryTorusUnit a E).val =
      algebraMap P (T a) (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E) := by
  change Units.coeHom (T a) (∏ j ∈ E, torusCoordinateUnit a j) =
    algebraMap P (T a) (∏ j ∈ E, algebraMap P P (X j))
  rw [map_prod,map_prod]
  rfl

def normalizedBoundaryNumerator (a : Fin 29) (E : Finset (Fin 5)) (q : ℕ) :
    (⋀[P]^q Ω[P⁄ℂ]) →ₗ[P] (⋀[T a]^q Ω[T a⁄ℂ]) :=
  ((LinearMap.lsmul (T a) (⋀[T a]^q Ω[T a⁄ℂ]) (boundaryTorusUnit a E)⁻¹.val).restrictScalars P).comp
    (coefficientExteriorMap ℂ P (T a) q)

theorem normalizedBoundaryFour_mem_mixed (a : Fin 29) (E : Finset (Fin 5))
    (w : logNumeratorLattice (K := ℂ) 4 (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E)) :
    normalizedBoundaryNumerator a E 4 w.val ∈
      Submodule.span P (Set.range (nativeMixedFourBasis a E)) := by
  let u := boundaryTorusUnit a E
  let t := etalePolynomialBoundaryProduct (K := ℂ) (A := P) E
  let W := (⋀[T a]^4 Ω[T a⁄ℂ])
  let f := ((LinearMap.lsmul (T a) W u⁻¹.val).restrictScalars P)
  let tB := etalePolynomialBoundaryProduct (K := ℂ) (A := T a) E
  have h := logNumeratorLattice_map_mixedFour (K := ℂ) (A := P) (B := T a) E
    (fun j _ => newtonTorus_coordinate_isUnit a j)
  have hy := Submodule.mem_map_of_mem (f := coefficientExteriorMap ℂ P (T a) 4) w.property
  rw [h] at hy
  have ht : tB = u.val := by
    rw [boundaryTorusUnit_val]
    change (∏ j ∈ E, algebraMap P (T a) (X j)) = algebraMap P (T a) (∏ j ∈ E, X j)
    rw [map_prod]
  have hf : (Submodule.span P (Set.range fun j => tB • nativeMixedFourBasis a E j)).map f ≤
      Submodule.span P (Set.range (nativeMixedFourBasis a E)) := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    change (u⁻¹).val • (etalePolynomialBoundaryProduct (K := ℂ) (A := T a) E • nativeMixedFourBasis a E j) ∈ _
    rw [show etalePolynomialBoundaryProduct (K := ℂ) (A := T a) E = u.val from ht,
      smul_smul,Units.inv_mul,one_smul]
    exact Submodule.subset_span ⟨j,rfl⟩
  exact hf (Submodule.mem_map_of_mem hy)

private theorem nativeMixedTopBasis_clear (a : Fin 29) (E : Finset (Fin 5)) :
    nativeMixedTopBasis a E topWedgeIndex =
      (boundaryTorusUnit a E)⁻¹.val •
        (etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := T a)).exteriorPower 5 topWedgeIndex := by
  let b := etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := T a)
  let e := etalePolynomialLogScale E (fun j _ => newtonTorus_coordinate_isUnit a j)
  unfold nativeMixedTopBasis etalePolynomialMixedWedgeBasis
  simp only [exteriorPower.basis_apply,exteriorPower.ιMulti_family]
  let J : Fin 5 ↪o Fin 5 := Set.powersetCard.ofFinEmbEquiv.symm topWedgeIndex
  have hArgs : ⇑(b.unitsSMul e) ∘ ⇑J = fun i => (e i).val • (b ∘ ⇑J) i := by
    funext i
    have hJ : J i = i := by
      change (Set.powersetCard.ofFinEmbEquiv.symm topWedgeIndex) i = i
      rw [topWedgeIndex_embedding]
      rfl
    simp only [Function.comp_apply,hJ,Basis.unitsSMul_apply,Units.smul_def]
  change exteriorPower.ιMulti (T a) 5 (⇑(b.unitsSMul e) ∘ ⇑J) =
    (boundaryTorusUnit a E)⁻¹.val • exteriorPower.ιMulti (T a) 5 (⇑b ∘ ⇑J)
  rw [hArgs,AlternatingMap.map_smul_univ]
  congr 1
  have hE (j : Fin 5) (hj : j ∈ E) :
      ((newtonTorus_coordinate_isUnit a j).unit : (T a)ˣ) = torusCoordinateUnit a j := by
    apply Units.ext
    exact (newtonTorus_coordinate_isUnit a j).unit_spec
  have he (j : Fin 5) : e j = if j ∈ E then (torusCoordinateUnit a j)⁻¹ else 1 := by
    by_cases hj : j ∈ E
    · simp [e,etalePolynomialLogScale,hj,hE j hj]
    · simp [e,etalePolynomialLogScale,hj]
  simp only [he]
  have hU : (∏ j : Fin 5, if j ∈ E then (torusCoordinateUnit a j)⁻¹ else 1) =
      (boundaryTorusUnit a E)⁻¹ := by
    rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,boundaryTorusUnit,Finset.prod_inv_distrib]
  have hV := congrArg (Units.coeHom (T a)) hU
  rw [map_prod] at hV
  exact hV

theorem normalizedBoundaryTop_mem_mixed (a : Fin 29) (E : Finset (Fin 5))
    (w : ⋀[P]^5 Ω[P⁄ℂ]) :
    normalizedBoundaryNumerator a E 5 w ∈
      Submodule.span P (Set.range (nativeMixedTopBasis a E)) := by
  let b : Module.Basis (Set.powersetCard (Fin 5) 5) P (⋀[P]^5 Ω[P⁄ℂ]) :=
    (etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := P)).exteriorPower 5
  have hw : w = b.repr w topWedgeIndex • b topWedgeIndex := by
    refine (b.sum_repr w).symm.trans ?_
    rw [Finset.sum_eq_single topWedgeIndex]
    · exact fun j _ h => (h (eq_topWedgeIndex j)).elim
    · exact fun h => (h (Finset.mem_univ topWedgeIndex)).elim
  have h : normalizedBoundaryNumerator a E 5 (b topWedgeIndex) = nativeMixedTopBasis a E topWedgeIndex := by
    change (boundaryTorusUnit a E)⁻¹.val • coefficientExteriorMap ℂ P (T a) 5 (b topWedgeIndex) = _
    rw [coefficientExteriorMap_coordinateBasis (K := ℂ) (A := P) (B := T a) 5 topWedgeIndex,
      nativeMixedTopBasis_clear]
  have he := (congrArg (normalizedBoundaryNumerator a E 5) hw).trans
    (map_smul (normalizedBoundaryNumerator a E 5) (b.repr w topWedgeIndex) (b topWedgeIndex))
  rw [h] at he
  exact he.symm ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨topWedgeIndex,rfl⟩)

private theorem polynomialExteriorToTorus_injective (a : Fin 29) (q : ℕ) :
    Function.Injective (coefficientExteriorMap ℂ P (T a) q) := by
  classical
  let b := (etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := P)).exteriorPower q
  let bT := (etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := T a)).exteriorPower q
  let f := coefficientExteriorMap ℂ P (T a) q
  have he : f ∘ ⇑b = ⇑bT := funext (coefficientExteriorMap_coordinateBasis (K := ℂ) (A := P) (B := T a) q)
  apply f.injective_of_linearIndependent b.span_eq
  rw [he]
  apply bT.linearIndependent.restrict_scalars
  simpa only [Algebra.smul_def, mul_one] using newtonChartTorus_injective a

theorem normalizedBoundaryNumerator_injective (a : Fin 29) (E : Finset (Fin 5)) (q : ℕ) :
    Function.Injective (normalizedBoundaryNumerator a E q) := by
  intro v w h
  apply polynomialExteriorToTorus_injective a q
  have he := congrArg ((boundaryTorusUnit a E).val • ·) h
  simpa only [normalizedBoundaryNumerator, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.lsmul_apply, smul_smul, Units.mul_inv, one_smul] using he

theorem normalizedBoundaryFour_image (a : Fin 29) (E : Finset (Fin 5)) :
    (logNumeratorLattice (K := ℂ) 4 (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E)).map
      (normalizedBoundaryNumerator a E 4) =
        Submodule.span P (Set.range (nativeMixedFourBasis a E)) := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact normalizedBoundaryFour_mem_mixed a E ⟨w,hw⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let L := logNumeratorLattice (K := ℂ) 4 (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E)
    let t := etalePolynomialBoundaryProduct (K := ℂ) (A := T a) E
    have ht : t = (boundaryTorusUnit a E).val := by
      rw [boundaryTorusUnit_val]
      change (∏ i ∈ E, algebraMap P (T a) (X i)) = algebraMap P (T a) (∏ i ∈ E, X i)
      rw [map_prod]
    have hm : t • nativeMixedFourBasis a E j ∈ L.map (coefficientExteriorMap ℂ P (T a) 4) := by
      unfold L
      rw [logNumeratorLattice_map_mixedFour E (fun i _ => newtonTorus_coordinate_isUnit a i)]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨w,hw,he⟩ := hm
    refine ⟨w,hw,?_⟩
    change (boundaryTorusUnit a E)⁻¹.val • coefficientExteriorMap ℂ P (T a) 4 w = _
    rw [he, ht, smul_smul, Units.inv_mul, one_smul]

theorem normalizedBoundaryTop_image (a : Fin 29) (E : Finset (Fin 5)) :
    (logNumeratorLattice (K := ℂ) 5 (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E)).map
      (normalizedBoundaryNumerator a E 5) =
        Submodule.span P (Set.range (nativeMixedTopBasis a E)) := by
  apply le_antisymm
  · rintro _ ⟨w,_,rfl⟩
    exact normalizedBoundaryTop_mem_mixed a E w
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [eq_topWedgeIndex j]
    let b := (etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := P)).exteriorPower 5
    refine ⟨b topWedgeIndex, ?_,?_⟩
    · rw [topForm_logNumeratorLattice (etalePolynomialKaehlerBasis (σ := Fin 5) (K := ℂ) (A := P))]
      exact Submodule.mem_top
    · change (boundaryTorusUnit a E)⁻¹.val • coefficientExteriorMap ℂ P (T a) 5 (b topWedgeIndex) = _
      rw [coefficientExteriorMap_coordinateBasis (K := ℂ) (A := P) (B := T a) 5 topWedgeIndex,
        nativeMixedTopBasis_clear]

private def normalizedBoundaryEquiv (a : Fin 29) (E : Finset (Fin 5)) (q : ℕ)
    (L : Submodule P (⋀[T a]^q Ω[T a⁄ℂ]))
    (h : (logNumeratorLattice (K := ℂ) q (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E)).map
      (normalizedBoundaryNumerator a E q) = L) :
    logNumeratorLattice (K := ℂ) q (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E) ≃ₗ[P] L := by
  let f := (normalizedBoundaryNumerator a E q).domRestrict
    (logNumeratorLattice (K := ℂ) q (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E))
  refine LinearEquiv.ofBijective (f.codRestrict L (fun w => h ▸ ⟨w.val,w.property,rfl⟩)) ⟨?_,?_⟩
  · intro v w he
    exact Subtype.ext (normalizedBoundaryNumerator_injective a E q (congrArg Subtype.val he))
  · intro w
    have hw : w.val ∈ (logNumeratorLattice (K := ℂ) q
        (etalePolynomialBoundaryProduct (K := ℂ) (A := P) E)).map
          (normalizedBoundaryNumerator a E q) := by
      rw [h]
      exact w.property
    obtain ⟨v,hv,he⟩ := hw
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩

/-- On a maximal Newton chart the actual boundary logarithmic four-form
numerators have precisely the five zero-pole coefficients. -/
def fourCoefficientSectionEquivBoundaryNumerator (a : Fin 29) :
    (∀ k : Fin 5, Γ(zeroPoleCoefficient (fourHeightIndex k), openFace (maximalFace a))) ≃+
      logNumeratorLattice (K := ℂ) 4
        (etalePolynomialBoundaryProduct (K := ℂ) (A := P) (chartBoundaryIndices a)) :=
  (fourCoefficientSectionEquivLog a).trans ((normalizedBoundaryEquiv a (chartBoundaryIndices a) 4 _
    (normalizedBoundaryFour_image a (chartBoundaryIndices a))).toAddEquiv.symm)

/-- The top zero-pole coefficient is the numerator of a logarithmic
five-form along the actual exceptional boundary. -/
def topCoefficientSectionEquivBoundaryNumerator (a : Fin 29) :
    Γ(zeroPoleCoefficient 5, openFace (maximalFace a)) ≃+
      logNumeratorLattice (K := ℂ) 5
        (etalePolynomialBoundaryProduct (K := ℂ) (A := P) (chartBoundaryIndices a)) :=
  (topCoefficientSectionEquivLog a).trans ((normalizedBoundaryEquiv a (chartBoundaryIndices a) 5 _
    (normalizedBoundaryTop_image a (chartBoundaryIndices a))).toAddEquiv.symm)

theorem normalized_fourCoefficientSectionEquivBoundaryNumerator (a : Fin 29)
    (x : ∀ k : Fin 5, Γ(zeroPoleCoefficient (fourHeightIndex k), openFace (maximalFace a))) :
    normalizedBoundaryNumerator a (chartBoundaryIndices a) 4
      (fourCoefficientSectionEquivBoundaryNumerator a x).val = (fourCoefficientSectionEquivLog a x).val :=
  congrArg Subtype.val ((normalizedBoundaryEquiv a (chartBoundaryIndices a) 4 _
    (normalizedBoundaryFour_image a (chartBoundaryIndices a))).apply_symm_apply
      (fourCoefficientSectionEquivLog a x))

theorem normalized_topCoefficientSectionEquivBoundaryNumerator (a : Fin 29)
    (x : Γ(zeroPoleCoefficient 5, openFace (maximalFace a))) :
    normalizedBoundaryNumerator a (chartBoundaryIndices a) 5
      (topCoefficientSectionEquivBoundaryNumerator a x).val = (topCoefficientSectionEquivLog a x).val :=
  congrArg Subtype.val ((normalizedBoundaryEquiv a (chartBoundaryIndices a) 5 _
    (normalizedBoundaryTop_image a (chartBoundaryIndices a))).apply_symm_apply
      (topCoefficientSectionEquivLog a x))

#print axioms normalizedBoundaryFour_mem_mixed
#print axioms normalizedBoundaryTop_mem_mixed
#print axioms fourCoefficientSectionEquivBoundaryNumerator
#print axioms topCoefficientSectionEquivBoundaryNumerator

end
end Mumford.Cubic.Toric
