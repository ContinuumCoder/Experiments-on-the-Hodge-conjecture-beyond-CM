import Mumford.CubicExceptionalOrbitFaces
import Mumford.CubicExceptionalCharacterLattice

/-! The Laurent equation of the open orbit on a strict exceptional
component is the corresponding normalized Newton face. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Matrix
open scoped Matrix Polynomial

noncomputable section

set_option maxHeartbeats 2600000

private abbrev Other (i : Fin 5) := {j : Fin 5 // j ≠ i}
private abbrev L (i : Fin 5) := AddMonoidAlgebra ℂ (Other i → ℤ)

private def orbitCoordinate (i k : Fin 5) : L i :=
  if h : k ≠ i then AddMonoidAlgebra.single (Pi.single (⟨k, h⟩ : Other i) 1) 1 else 0

/-- Restriction sets the boundary coordinate to zero and takes Laurent
coordinates on the other axes of the strict Newton chart. -/
def toOrbitLaurent (i : Fin 5) : MvPolynomial (Fin 5) ℂ →+* L i :=
  eval₂Hom (algebraMap ℂ (L i)) (orbitCoordinate i)

theorem toOrbitLaurent_X (i k : Fin 5) :
    toOrbitLaurent i (X k) = if h : k ≠ i then
      AddMonoidAlgebra.single (Pi.single (⟨k,h⟩ : Other i) 1) 1 else 0 := by
  simp [toOrbitLaurent, orbitCoordinate]

private theorem single_one_prod {M : Type*} [AddCommMonoid M] (s : Finset (Fin 5)) (x : Fin 5 → M) :
    (∏ k ∈ s, AddMonoidAlgebra.single (x k) (1 : ℂ)) = AddMonoidAlgebra.single (∑ k ∈ s, x k) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, AddMonoidAlgebra.single_mul_single, one_mul]

private theorem toOrbitLaurent_monomial (i : Fin 5) (e : Fin 5 →₀ ℕ) (c : ℂ) :
    toOrbitLaurent i (monomial e c) =
      if e i = 0 then AddMonoidAlgebra.single (fun k : Other i => (e k : ℤ)) c else 0 := by
  classical
  change (monomial e c).eval₂ _ _ = _
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  by_cases h : e i = 0
  · rw [if_pos h]
    let x (j : Fin 5) : Other i → ℤ :=
      fun k => if j = k.val then (e j : ℤ) else 0
    have hx (k : Fin 5) :
        orbitCoordinate i k ^ e k = AddMonoidAlgebra.single (x k) (1 : ℂ) := by
      by_cases he : k = i
      · subst k
        have hz : x i = 0 := by funext l; simp [x, h]
        rw [h, hz, pow_zero]
        rfl
      · rw [orbitCoordinate, dif_pos he, AddMonoidAlgebra.single_pow, one_pow]
        congr 1
        funext j
        by_cases hej : k = j.val
        · have hkj : (⟨k,he⟩ : Other i) = j := Subtype.ext hej
          simp [x, hkj, hej, Pi.single_apply]
        · have hkj : (⟨k,he⟩ : Other i) ≠ j := fun z => hej (congrArg Subtype.val z)
          simp [x, hkj, hej, Pi.single_apply, Ne.symm hkj]
    simp_rw [hx]
    rw [single_one_prod]
    change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (∑ k, x k) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    congr 1
    funext j
    rw [Finset.sum_apply]
    simp [x]
  · rw [if_neg h]
    have hz : ∏ k, orbitCoordinate i k ^ e k = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [orbitCoordinate, zero_pow h]
    rw [hz, mul_zero]

def polynomialCharacter : (NewtonVariable →₀ ℕ) →+ LatticeCharacter where
  toFun d k := (d (variableIndex.symm k) : ℤ)
  map_zero' := rfl
  map_add' d e := funext fun k => Int.natCast_add _ _

private theorem chartCharacterPowers_polynomialCharacter (a : Fin 29) (d : NewtonVariable →₀ ℕ) (k : Fin 5) :
    chartCharacterPowers a (polynomialCharacter d) k = (chartPower a d k : ℤ) := by
  rw [chartCharacterPowers_eq_pairing, characterPairing]
  simp only [chartPower, Finsupp.weight_eq_sum, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  let g (j : Fin 5) : ℤ := (d (variableIndex.symm j) : ℤ) * (ray ((chart a).point k) j : ℤ)
  change (∑ j, g j) = _
  rw [← Equiv.sum_comp variableIndex g]
  apply Finset.sum_congr rfl
  intro j _
  simp [g, naturalWeight, mul_comm]

private theorem chartCharacterPowers_zsmul (a : Fin 29) (c : ℤ) (u : LatticeCharacter) :
    chartCharacterPowers a (c • u) = c • chartCharacterPowers a u := by
  exact Matrix.mulVec_smul _ _ _

def faceOrbitHom (a : Fin 29) (i : Fin 5) (hi : 5 ≤ ((chart a).point i).val) :
    MvPolynomial NewtonVariable ℂ →+* L i :=
  AddMonoidAlgebra.mapDomainRingHom ℂ
    ((rayOrbitChartCharacters a i).toAddMonoidHom.comp
      ((normalizeRayCharacter ((chart a).point i) hi).comp polynomialCharacter))

theorem laurentMonomial_isUnit {M : Type*} [AddCommGroup M] (u : M) :
    IsUnit (AddMonoidAlgebra.single u (1 : ℂ)) := by
  have hu : AddMonoidAlgebra.single u (1 : ℂ) * AddMonoidAlgebra.single (-u) (1 : ℂ) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
    rfl
  exact ⟨⟨_, _, hu, (mul_comm _ _).trans hu⟩, rfl⟩

abbrev RaySliceRing (r : Fin 11) := AddMonoidAlgebra ℂ ({j : Fin 5 // j ≠ raySliceOmitted r} → ℤ)

def normalizedFaceLaurentHom (r : Fin 11) (hr : 5 ≤ r.val) :
    MvPolynomial NewtonVariable ℂ →+* RaySliceRing r :=
  AddMonoidAlgebra.mapDomainRingHom ℂ ((raySliceCharacters r hr).toAddMonoidHom.comp
    ((normalizeRayCharacter r hr).comp polynomialCharacter))

def orbitLaurentSlice (a : Fin 29) (i : Fin 5) (hi : 5 ≤ ((chart a).point i).val) :
    L i ≃+* RaySliceRing ((chart a).point i) :=
  AddMonoidAlgebra.mapDomainRingEquiv ℂ ((rayOrbitChartCharacters a i).symm.trans
    (raySliceCharacters ((chart a).point i) hi))

theorem orbitLaurentSlice_face (a : Fin 29) (i : Fin 5) (hi : 5 ≤ ((chart a).point i).val)
    (F : MvPolynomial NewtonVariable ℂ) :
    orbitLaurentSlice a i hi (faceOrbitHom a i hi F) = normalizedFaceLaurentHom ((chart a).point i) hi F := by
  change ((orbitLaurentSlice a i hi).toRingHom.comp (faceOrbitHom a i hi)) F = _
  rw [orbitLaurentSlice, AddMonoidAlgebra.toRingHom_mapDomainRingEquiv, faceOrbitHom,
    ← AddMonoidAlgebra.mapDomainRingHom_comp, normalizedFaceLaurentHom]
  apply congrArg (fun k : (NewtonVariable →₀ ℕ) →+ _ => AddMonoidAlgebra.mapDomainRingHom ℂ k F)
  apply AddMonoidHom.ext
  intro d
  change raySliceCharacters ((chart a).point i) hi ((rayOrbitChartCharacters a i).symm
    (rayOrbitChartCharacters a i (normalizeRayCharacter ((chart a).point i) hi (polynomialCharacter d)))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

private theorem faceOrbitHom_X_isUnit (a : Fin 29) (i : Fin 5)
    (hi : 5 ≤ ((chart a).point i).val) (k : NewtonVariable) :
    IsUnit (faceOrbitHom a i hi (X k)) := by
  change IsUnit (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (Finsupp.single k 1) 1))
  rw [AddMonoidAlgebra.mapDomain_single]
  exact laurentMonomial_isUnit _

private theorem faceOrbitHom_C_isUnit (a : Fin 29) (i : Fin 5)
    (hi : 5 ≤ ((chart a).point i).val) (κ : ℂ) (hκ : κ ≠ 0) :
    IsUnit (faceOrbitHom a i hi (C κ)) := by
  change IsUnit (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 κ))
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  change IsUnit (algebraMap ℂ (L i) κ)
  exact (isUnit_iff_ne_zero.mpr hκ).map (algebraMap ℂ (L i))

private def comparisonCharacter (a : Fin 29) (i : Fin 5) : Other i → ℤ :=
  fun k => (minimumExponent a i : ℤ) * chartCharacterPowers a (normalizationCharacter ((chart a).point i)) k -
    (minimumExponent a k : ℤ)

private theorem orbitTerm_eq_normalizedFaceTerm (a : Fin 29) (i : Fin 5) (hi : 5 ≤ ((chart a).point i).val)
    (d : NewtonVariable →₀ ℕ) (c : ℂ) (hd : ∀ k, minimumExponent a k ≤ chartPower a d k)
    (hFace : strictPower a d i = 0) :
    toOrbitLaurent i (monomial (strictPower a d) c) =
      AddMonoidAlgebra.single (comparisonCharacter a i) (1 : ℂ) * faceOrbitHom a i hi (monomial d c) := by
  rw [toOrbitLaurent_monomial, if_pos hFace]
  change _ = _ * AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single d c)
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  funext k
  have hdi : chartPower a d i = minimumExponent a i := by
    rw [strictPower_apply] at hFace
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hFace) (hd i)
  change ((strictPower a d k : ℕ) : ℤ) = comparisonCharacter a i k +
    chartCharacterPowers a
      (polynomialCharacter d - (characterPairing (polynomialCharacter d) ((chart a).point i)) •
        normalizationCharacter ((chart a).point i)) k
  rw [← chartCharacterPowers_eq_pairing a _ i, chartCharacterPowers_polynomialCharacter a d i, hdi]
  have hsub (u v : LatticeCharacter) :
      chartCharacterPowers a (u - v) = chartCharacterPowers a u - chartCharacterPowers a v := by
    exact Matrix.mulVec_sub _ _ _
  rw [hsub, Pi.sub_apply, chartCharacterPowers_zsmul, Pi.smul_apply, zsmul_eq_mul,
    chartCharacterPowers_polynomialCharacter, strictPower_apply, Int.natCast_sub (hd k)]
  simp only [comparisonCharacter, Int.cast_id]
  ring

/-- The normalized Newton face defines the actual Laurent equation of
the strict exceptional orbit. The factor in front is an invertible
Laurent monomial. -/
theorem strictOrbitLaurent_eq_normalizedFace (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) (i : Fin 5) (hi : 5 ≤ ((chart a).point i).val) :
    toOrbitLaurent i (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)) =
      AddMonoidAlgebra.single (comparisonCharacter a i) (1 : ℂ) *
        faceOrbitHom a i hi (exceptionalInitialAtRay κ δ f ((chart a).point i)) := by
  classical
  let F := normalizedLocalPolynomial κ δ f + G
  have hF (d) (hd : d ∈ F.support) (k) : minimumExponent a k ≤ chartPower a d k :=
    normalized_chart_exponent_le κ δ f hκ ht G hG a k d hd
  have hWeight : stratumWeight a {i} = realWeight ((chart a).point i) := by
    funext k
    simp [stratumWeight]
  have hFace : exceptionalInitialAtRay κ δ f ((chart a).point i) =
      ∑ d ∈ stratumSupport a {i} F, monomial d (F.coeff d) := by
    rw [← correctedInitial_eq_exceptionalInitialAtRay κ δ f G hG _ hi, ← hWeight]
    exact stratum_initial_eq_sum a _ F hF
  change toOrbitLaurent i (strictPolynomial a F) = _
  rw [strictPolynomial, hFace, map_sum, map_sum, Finset.mul_sum, stratumSupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : strictPower a d i = 0
  · rw [if_pos (by simpa using h)]
    exact orbitTerm_eq_normalizedFaceTerm a i hi d _ (hF d hd) h
  · rw [if_neg (by simpa using h), toOrbitLaurent_monomial, if_neg h]

/-- The two monomial faces give the unit ideal in the corresponding
actual open exceptional orbit rings. -/
theorem strictOrbitLaurent_isUnit_of_monomial (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) (i : Fin 5) (hi : 5 ≤ ((chart a).point i).val)
    (hr : (chart a).point i = 8 ∨ (chart a).point i = 10) :
    IsUnit (toOrbitLaurent i (strictPolynomial a (normalizedLocalPolynomial κ δ f + G))) := by
  rw [strictOrbitLaurent_eq_normalizedFace κ δ f hκ ht G hG a i hi]
  apply (laurentMonomial_isUnit _).mul
  rcases hr with h | h
  · rw [h, (lowerExceptionalInitials κ δ f).1, cubicFaceMonomial]
    simp only [map_mul]
    exact (((faceOrbitHom_C_isUnit a i hi κ hκ).mul (faceOrbitHom_X_isUnit a i hi _)).mul
      (faceOrbitHom_X_isUnit a i hi _)).mul (faceOrbitHom_X_isUnit a i hi _)
  · rw [h, (lowerExceptionalInitials κ δ f).2.2, map_pow]
    exact (faceOrbitHom_X_isUnit a i hi _).pow _

#print axioms strictOrbitLaurent_eq_normalizedFace
#print axioms strictOrbitLaurent_isUnit_of_monomial

end
end Mumford.Cubic.Toric
