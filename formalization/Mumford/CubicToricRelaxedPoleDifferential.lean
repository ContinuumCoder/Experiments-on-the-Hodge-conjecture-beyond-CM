import Mumford.CubicToricRelaxedPole
import Mumford.CubicNativeCoefficientDifferential
import Mumford.CubicNativeLogDifferential
import Mumford.CubicNativePoleDifferential
import Mathlib.Algebra.MonoidAlgebra.Support

/-! The simple-pole exterior differential has its double-pole
numerator in the corresponding coefficient module on each Newton face. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped Pointwise

noncomputable section

set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

private theorem coefficientEuler_pairing_nonzero (k : Fin 5) (P : LaurentRing)
    {u : LatticeCharacter} (hu : u ∈ (coefficientEuler k P).coeff.support) :
    u ∈ P.coeff.support ∧ u k ≠ 0 := by
  have h := Finsupp.mem_support_iff.mp hu
  rw [coefficientEuler,AddMonoidAlgebra.coeff_ofCoeff,differentiateCoefficient_apply] at h
  exact ⟨Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h),
    fun he => h (by simp [exteriorCoefficient,he])⟩

private theorem omittedRay_pairing (k : Fin 5) (u : LatticeCharacter) (p : Fin 11)
    (hp : p.val = k.val) : characterPairing u p = u k := by
  have hr : p.val < 5 := by rw [hp]; exact k.isLt
  unfold characterPairing
  simp_rw [coordinate_ray p hr,hp]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [show k.val ≠ i.val from fun he => hi (Fin.ext he.symm)]
  · simp

private theorem omittedRay_minimum (k : Fin 5) (p : Fin 11) (hp : p.val = k.val) :
    rayMinimum p = 0 ∧ oldBoundaryOffset k p = 0 ∧ zeroPoleHeight 5 p = 1 := by
  revert k p
  decide

private theorem otherRay_offsets (k : Fin 5) (p : Fin 11) (hp : p.val ≠ k.val) :
    oldBoundaryOffset k p = zeroPoleHeight 5 p := by
  revert k p
  decide

private theorem relaxedPoleProduct_bound (k : Fin 5) (p : Fin 11) (a b : LatticeCharacter)
    (ha : (rayMinimum p : ℤ) ≤ characterPairing a p)
    (hb : RayHeight.heightThreshold (simplePoleHeight k) p ≤ characterPairing b p)
    (hDifferentiated : a k ≠ 0 ∨ b k ≠ 0) :
    RayHeight.heightThreshold doublePoleHeight p ≤ characterPairing (a + b) p := by
  rw [characterPairing_add]
  by_cases hp : p.val = k.val
  · obtain ⟨hm,ho,hz⟩ := omittedRay_minimum k p hp
    rw [omittedRay_pairing k a p hp,hm,Nat.cast_zero] at ha
    rw [omittedRay_pairing k b p hp,simplePoleHeight_cast,rayThreshold,hm,ho] at hb
    rw [omittedRay_pairing k a p hp,omittedRay_pairing k b p hp]
    simp only [RayHeight.heightThreshold,doublePoleHeight,hm,hz,mul_zero,zero_add,Nat.cast_one]
    rcases hDifferentiated with h | h <;> omega
  · simp only [RayHeight.heightThreshold,doublePoleHeight,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    rw [simplePoleHeight_cast,rayThreshold,otherRay_offsets k p hp] at hb
    omega

private theorem relaxedPoleProduct_left (S : NewtonFace) (P Z : LaurentRing) (k : Fin 5)
    (hP : ∀ u ∈ P.coeff.support, ∀ p ∈ S.val, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (hZ : RayHeight.laurentThresholdSupports S (simplePoleHeight k) Z) :
    RayHeight.laurentThresholdSupports S doublePoleHeight (P * coefficientEuler k Z) := by
  intro u hu p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset P (coefficientEuler k Z) hu)
  obtain ⟨hbZ,hbk⟩ := coefficientEuler_pairing_nonzero k Z hb
  exact relaxedPoleProduct_bound k p a b (hP a ha p hp) (hZ b hbZ p hp) (Or.inr hbk)

private theorem relaxedPoleProduct_right (S : NewtonFace) (P Z : LaurentRing) (k : Fin 5)
    (hP : ∀ u ∈ P.coeff.support, ∀ p ∈ S.val, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (hZ : RayHeight.laurentThresholdSupports S (simplePoleHeight k) Z) :
    RayHeight.laurentThresholdSupports S doublePoleHeight (coefficientEuler k P * Z) := by
  intro u hu p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset (coefficientEuler k P) Z hu)
  obtain ⟨haP,hak⟩ := coefficientEuler_pairing_nonzero k P ha
  exact relaxedPoleProduct_bound k p a b (hP a haP p hp) (hZ b hb p hp) (Or.inl hak)

/-- The numerator of (d(Z/P)) in the oriented common torus frame.
The expression fixes the sign of the wedge omitting each coordinate. -/
def relaxedPoleDifferentialCoefficient (P : LaurentRing) (Z : Fin 5 → LaurentRing) :
    LaurentRing :=
  ∑ k, (P * coefficientEuler k (Z k) - coefficientEuler k P * Z k)

def relaxedPoleDifferentialAddHom (P : LaurentRing) : (Fin 5 → LaurentRing) →+ LaurentRing where
  toFun := relaxedPoleDifferentialCoefficient P
  map_zero' := by simp [relaxedPoleDifferentialCoefficient,coefficientEuler]
  map_add' a b := by
    simp only [relaxedPoleDifferentialCoefficient,Pi.add_apply,coefficientEuler_add,mul_add,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    abel

theorem relaxedPoleDifferentialCoefficient_support (S : NewtonFace) (P : LaurentRing)
    (Z : Fin 5 → LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p ∈ S.val, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (hZ : ∀ k, RayHeight.laurentThresholdSupports S (simplePoleHeight k) (Z k)) :
    RayHeight.laurentThresholdSupports S doublePoleHeight (relaxedPoleDifferentialCoefficient P Z) := by
  apply (rayHeightLaurentSubmodule_mem doublePoleHeight S _).mp
  apply Submodule.sum_mem
  intro k _
  exact Submodule.sub_mem _
    ((rayHeightLaurentSubmodule_mem doublePoleHeight S _).mpr (relaxedPoleProduct_left S P (Z k) k hP (hZ k)))
    ((rayHeightLaurentSubmodule_mem doublePoleHeight S _).mpr (relaxedPoleProduct_right S P (Z k) k hP (hZ k)))

abbrev SimplePoleFaceSections (S : NewtonFace) :=
  ∀ k : Fin 5, Γ(simplePoleCoefficient k, openFace S)

def simplePoleFaceExpansion (S : NewtonFace) (z : SimplePoleFaceSections S) (k : Fin 5) :
    LaurentRing :=
  AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion (simplePoleHeight k) S (z k))

private theorem simplePoleFaceExpansion_support (S : NewtonFace) (z : SimplePoleFaceSections S)
    (k : Fin 5) : RayHeight.laurentThresholdSupports S (simplePoleHeight k) (simplePoleFaceExpansion S z k) :=
  RayHeight.toricCoefficientSectionExpansion_support (simplePoleHeight k) S (z k)

private theorem exists_relaxedPoleDifferentialSection (S : NewtonFace) (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p ∈ S.val, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (z : SimplePoleFaceSections S) : ∃ w : Γ(doublePoleCoefficient, openFace S),
      RayHeight.toricCoefficientSectionExpansion doublePoleHeight S w =
        (relaxedPoleDifferentialCoefficient P (simplePoleFaceExpansion S z)).coeff :=
  RayHeight.exists_toricCoefficientSectionExpansion doublePoleHeight S _
    (relaxedPoleDifferentialCoefficient_support S P _ hP (simplePoleFaceExpansion_support S z))

/-- The differential on the actual sections of the two coefficient
modules. The construction uses the native Laurent expansion on the
chosen face. -/
def relaxedPoleDifferentialSection (S : NewtonFace) (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p ∈ S.val, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (z : SimplePoleFaceSections S) : Γ(doublePoleCoefficient, openFace S) :=
  (exists_relaxedPoleDifferentialSection S P hP z).choose

theorem relaxedPoleDifferentialSection_expansion (S : NewtonFace) (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p ∈ S.val, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (z : SimplePoleFaceSections S) :
    RayHeight.toricCoefficientSectionExpansion doublePoleHeight S
      (relaxedPoleDifferentialSection S P hP z) =
      (relaxedPoleDifferentialCoefficient P (simplePoleFaceExpansion S z)).coeff :=
  (exists_relaxedPoleDifferentialSection S P hP z).choose_spec

/-- The simple-pole differential commutes with all restrictions of
Newton faces. -/
theorem relaxedPoleDifferentialSection_restrict {S T : NewtonFace} (h : S ≤ T) (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p ∈ T.val, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (z : SimplePoleFaceSections T) :
    doublePoleCoefficient.presheaf.map (homOfLE (openFace_le h)).op
      (relaxedPoleDifferentialSection T P hP z) =
    relaxedPoleDifferentialSection S P (fun u hu p hp => hP u hu p (h hp))
      (fun k => (simplePoleCoefficient k).presheaf.map (homOfLE (openFace_le h)).op (z k)) := by
  apply RayHeight.toricCoefficientSectionExpansion_injective doublePoleHeight S
  rw [RayHeight.toricCoefficientSectionExpansion_restrict _ h,
    relaxedPoleDifferentialSection_expansion,relaxedPoleDifferentialSection_expansion]
  apply congrArg (fun v : Fin 5 → LaurentRing => (relaxedPoleDifferentialCoefficient P v).coeff)
  funext k
  simp only [simplePoleFaceExpansion,RayHeight.toricCoefficientSectionExpansion_restrict _ h]

private def exponentCharacter (d : NewtonVariable →₀ ℕ) : LatticeCharacter :=
  fun k => (d (variableIndex.symm k) : ℤ)

private theorem chartPower_cast_pairing (a : Fin 29) (d : NewtonVariable →₀ ℕ) (i : Fin 5) :
    (chartPower a d i : ℤ) = characterPairing (exponentCharacter d) ((chart a).point i) := by
  rw [chartPower,Finsupp.weight_eq_sum,Nat.cast_sum]
  unfold characterPairing
  refine Fintype.sum_equiv variableIndex _ _ ?_
  intro j
  simp [naturalWeight,exponentCharacter,nsmul_eq_mul,Nat.cast_mul,mul_comm]

open MvPolynomial in
open scoped Polynomial in
/-- The corrected Newton equation satisfies the denominator bounds
on every ray of the actual subdivision. -/
theorem normalizedEquation_laurentSupport (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    let F := normalizedLocalPolynomial κ δ f + G
    let P := ambientToLaurent (rename variableIndex F)
    ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p := by
  classical
  intro F P u hu p
  change u ∈ (Finsupp.mapDomain integerCharacterOfExponents
    (rename variableIndex F).coeff).support at hu
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  change d ∈ (rename variableIndex F).support at hd
  rw [support_rename_of_injective variableIndex.injective] at hd
  obtain ⟨e,heF,hde⟩ := Finset.mem_image.mp hd
  have hu' : u = exponentCharacter e := by
    rw [← he,← hde]
    funext i
    change ((Finsupp.mapDomain variableIndex e) i : ℤ) = (e (variableIndex.symm i) : ℤ)
    rw [show i = variableIndex (variableIndex.symm i) from (variableIndex.apply_symm_apply i).symm,
      variableIndex.symm_apply_apply,Finsupp.mapDomain_apply_of_injective variableIndex.injective]
  have hRay (q : Fin 11) : ∃ (a : Fin 29) (i : Fin 5), (chart a).point i = q := by
    revert q
    decide
  obtain ⟨a,i,rfl⟩ := hRay p
  rw [hu',rayMinimum_eq_chart,← chartPower_cast_pairing]
  exact_mod_cast normalized_chart_exponent_le κ δ f hκ ht G hG a i e heF

private theorem relaxedPoleDifferentialCoefficient_eq (P : LaurentRing) (Z : Fin 5 → LaurentRing) :
    relaxedPoleDifferentialCoefficient P Z =
      2 • (P * ∑ k, coefficientEuler k (Z k)) - ∑ k, coefficientEuler k (P * Z k) := by
  rw [Finset.mul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [coefficientEuler_mul,two_nsmul]
  abel

private theorem coefficientLaurentFour_scale (P : LaurentRing) (Z : Fin 5 → LaurentRing) :
    coefficientLaurentFour (fun k => P * Z k) = P • coefficientLaurentFour Z := by
  unfold coefficientLaurentFour unsignedLaurentFourTerm
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun k _ => mul_smul P (Z k) _)

/-- The numerator formula for the relaxed differential holds in the
original Laurent module, before inverting the defining equation. -/
theorem nativeRelaxedDifferentialNumerator_coefficient (P : LaurentRing) (Z : Fin 5 → LaurentRing) :
    P • nativeExteriorDerivative LaurentRing 4 (coefficientLaurentFour Z) -
      logNumeratorMap 4 P (coefficientLaurentFour Z) =
    intrinsicLaurentTop (relaxedPoleDifferentialCoefficient P Z) := by
  calc
    _ = 2 • (P • nativeExteriorDerivative LaurentRing 4 (coefficientLaurentFour Z)) -
        nativeExteriorDerivative LaurentRing 4 (P • coefficientLaurentFour Z) := by
      rw [nativeExteriorDerivative_smul, two_nsmul]
      abel
    _ = _ := by
      rw [← coefficientLaurentFour_scale, native_D_coefficientLaurentFour,
        native_D_coefficientLaurentFour, relaxedPoleDifferentialCoefficient_eq]
      let ω := exteriorPower.ιMulti LaurentRing 5
        (fun j => unitLogDifferential (K := ℂ) (originalTorusCoordinateUnit j))
      let x := ∑ k, coefficientEuler k (Z k)
      let y := ∑ k, coefficientEuler k (P * Z k)
      change 2 • (P • (x • ω)) - y • ω = (2 • (P * x) - y) • ω
      rw [← mul_smul P x, two_nsmul, two_nsmul]
      exact ((sub_smul (P*x + P*x) y ω).trans
        (congrArg (· - y • ω) (add_smul (P*x) (P*x) ω))).symm

set_option maxHeartbeats 750000 in
/-- After the equation becomes a unit, the relaxed differential on
the Newton coefficients gives the native exterior derivative of the
simple pole. This applies to the algebraic localization away from the
divisor and to further restrictions from it. -/
theorem nativeExteriorDerivative_relaxedPole {A : Type} [CommRing A] [Algebra ℂ A]
    (f : LaurentRing →ₐ[ℂ] A) (P : LaurentRing) (g : Aˣ) (hg : g.val = f P) (Z : Fin 5 → LaurentRing) :
    nativeExteriorDerivative A 4 (g⁻¹.val • formsMap (CommAlgCat.ofHom f) 4 (coefficientLaurentFour Z)) =
      (g⁻¹.val)^2 • formsMap (CommAlgCat.ofHom f) 5
        (intrinsicLaurentTop (relaxedPoleDifferentialCoefficient P Z)) := by
  let F := CommAlgCat.ofHom f
  let η (k : Fin 5) := formsMap F 4 (unsignedLaurentFourTerm k (Z k))
  have hScalar (n : ℕ) (c : LaurentRing) (ω : ⋀[LaurentRing]^n Ω[LaurentRing⁄ℂ]) :
      formsMap F n (c • ω) = f c • formsMap F n ω := formsMap_smul F n c ω
  have hEach (k : Fin 5) :
      nativeExteriorDerivative A 4 (g⁻¹.val • η k) =
        (g⁻¹.val)^2 • (2 • (g.val • nativeExteriorDerivative A 4 (η k)) -
          nativeExteriorDerivative A 4 (g.val • η k)) := by
    let v (j : Fin 4) : A := f (originalTorusCoordinateUnit (k.succAbove j)).val
    let c : A := f (Z k * ∏ j : Fin 4, (originalTorusCoordinateUnit (k.succAbove j))⁻¹.val)
    have he : η k = c • exteriorPower.ιMulti A 4 (fun j => D ℂ A (v j)) := by
      unfold η
      rw [unsignedLaurentFourTerm_eq_symbol,hScalar,formsMap_mk]
      congr 1
      have hD (j : Fin 4) : oneFormsMap F (D ℂ LaurentRing
          (originalTorusCoordinateUnit (k.succAbove j)).val) = D ℂ A (v j) :=
        oneFormsMap_D F _
      exact congrArg (exteriorPower.ιMulti A 4) (funext hD)
    rw [he]
    exact nativeExteriorDerivative_div_symbol 4 g c v
  have hSum : formsMap F 4 (coefficientLaurentFour Z) = ∑ k, η k := by
    simp only [coefficientLaurentFour,map_sum,η]
  have hDiv :
      nativeExteriorDerivative A 4 (g⁻¹.val • formsMap F 4 (coefficientLaurentFour Z)) =
        (g⁻¹.val)^2 • (2 • (g.val • nativeExteriorDerivative A 4 (formsMap F 4 (coefficientLaurentFour Z))) -
          nativeExteriorDerivative A 4 (g.val • formsMap F 4 (coefficientLaurentFour Z))) := by
    simp only [hSum,Finset.smul_sum,map_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => hEach k)
  rw [hDiv,hg]
  have hs : f P • formsMap F 4 (coefficientLaurentFour Z) =
      formsMap F 4 (coefficientLaurentFour (fun k => P * Z k)) := by
    rw [coefficientLaurentFour_scale,hScalar]
  rw [hs,nativeExteriorDerivative_natural,nativeExteriorDerivative_natural,native_D_coefficientLaurentFour,
    native_D_coefficientLaurentFour,relaxedPoleDifferentialCoefficient_eq]
  congr 1
  let L : LaurentRing →+ (⋀[A]^5 Ω[A⁄ℂ]) :=
    { toFun := fun a => formsMap F 5 (intrinsicLaurentTop a)
      map_zero' := by simp [intrinsicLaurentTop]
      map_add' := by intro a b; simp only [intrinsicLaurentTop,add_smul,map_add] }
  let a := ∑ k, coefficientEuler k (Z k)
  let b := ∑ k, coefficientEuler k (P * Z k)
  change 2 • (f P • L a) - L b = L (2 • (P * a) - b)
  have hP : L (P * a) = f P • L a := by
    change formsMap F 5 (intrinsicLaurentTop (P * a)) =
      f P • formsMap F 5 (intrinsicLaurentTop a)
    rw [intrinsicLaurentTop,intrinsicLaurentTop,mul_smul,hScalar]
  rw [map_sub,map_nsmul,hP]

#print axioms relaxedPoleDifferentialCoefficient_support
#print axioms nativeExteriorDerivative_relaxedPole
#print axioms nativeRelaxedDifferentialNumerator_coefficient
#print axioms relaxedPoleDifferentialSection_restrict
#print axioms normalizedEquation_laurentSupport

end
end Mumford.Cubic.Toric
