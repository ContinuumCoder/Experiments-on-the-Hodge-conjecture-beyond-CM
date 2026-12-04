import Mumford.CubicToricRelaxedPoleDifferential
import Mumford.CubicNewtonStrictLogCech
import MumfordHodgeComputer.CechFirstDegree

/-! The native Laurent coefficient Čech bicomplex of the relaxed
Newton pole complex, with the actual exterior differential. -/

namespace MumfordHodgeComputer.CubicRelaxedPoleCech

open CategoryTheory HodgeComputer.CechDeRham Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

noncomputable section
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false

local instance : Algebra NewtonAmbientRing LaurentRing := ambientToLaurent.toAlgebra

abbrev FourRow (p : ℕ) := ∀ k : Fin 5, LinearNewtonCochain (simplePoleHeight k) p
abbrev FiveRow (p : ℕ) := LinearNewtonCochain doublePoleHeight p

private theorem linearNewtonDelta_apply_coe (s : RayHeight.RayHeight) (p : ℕ)
    (z : LinearNewtonCochain s p) (f : Fin (p + 2) → Fin 29) :
    (linearNewtonDelta s p z f : LaurentRing) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • (z (f ∘ j.succAbove) : LaurentRing) := by
  exact AddMonoidAlgebra.coeff_injective
    ((linearNewtonDelta_coeff s p z f).trans (by
      rw [AddMonoidAlgebra.coeff_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (map_zsmul (AddMonoidAlgebra.coeffAddEquiv : LaurentRing ≃+ (LatticeCharacter →₀ ℂ))
        _ _).symm))

private def verticalValue (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (p : ℕ) (z : FourRow p) (f : Fin (p+1) → Fin 29) :
    rayHeightLaurentSubmodule doublePoleHeight (tupleFace p f) := by
  let S := tupleFace p f
  let Z (k : Fin 5) : LaurentRing := (z k f).val
  have hZ (k : Fin 5) : RayHeight.laurentThresholdSupports S (simplePoleHeight k) (Z k) :=
    (rayHeightLaurentSubmodule_mem (simplePoleHeight k) S (Z k)).mp (z k f).property
  have h := relaxedPoleDifferentialCoefficient_support S P Z (fun u hu s _ => hP u hu s) hZ
  exact ⟨relaxedPoleDifferentialAddHom P Z,
    (rayHeightLaurentSubmodule_mem doublePoleHeight S (relaxedPoleDifferentialAddHom P Z)).mpr h⟩

private def verticalAddHom (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p) (p : ℕ) :
    FourRow p →+ FiveRow p where
  toFun := verticalValue P hP p
  map_zero' := by
    funext f
    apply Subtype.ext
    change relaxedPoleDifferentialAddHom P 0 = 0
    rw [map_zero]
  map_add' := by
    intro z w
    funext f
    apply Subtype.ext
    change relaxedPoleDifferentialAddHom P
      ((fun k => (z k f : LaurentRing)) + (fun k => (w k f : LaurentRing))) = _
    rw [map_add]
    rfl

private def vertical (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p) (p : ℕ) :
    FourRow p →ₗ[ℤ] FiveRow p :=
  (verticalAddHom P hP p).toIntLinearMap

private def fourH (p : ℕ) : FourRow p →ₗ[ℤ] FourRow (p + 1) :=
  LinearMap.pi fun k => ((linearNewtonDelta (simplePoleHeight k) p).restrictScalars ℤ).comp
    (LinearMap.proj (i := k))

private def fiveH (p : ℕ) : FiveRow p →ₗ[ℤ] FiveRow (p + 1) :=
  (linearNewtonDelta doublePoleHeight p).restrictScalars ℤ

private theorem horizontal_square (s : RayHeight.RayHeight) (p : ℕ) (x : LinearNewtonCochain s p) :
    linearNewtonDelta s (p+1) (linearNewtonDelta s p x) = 0 := by
  obtain ⟨a,rfl⟩ := (nativeToLinearNewtonCochain_bijective s p).surjective x
  rw [← nativeToLinearNewtonCochain_delta,← nativeToLinearNewtonCochain_delta,
    nativeNewtonDelta_square,map_zero]

private theorem vertical_comm (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p) (p : ℕ) :
    (vertical P hP (p+1)).comp (fourH p) = (fiveH p).comp (vertical P hP p) := by
  apply LinearMap.ext
  intro x
  funext f
  apply Subtype.ext
  change relaxedPoleDifferentialAddHom P
      (fun k => (linearNewtonDelta (simplePoleHeight k) p (x k) f : LaurentRing)) =
    (linearNewtonDelta doublePoleHeight p (vertical P hP p x) f : LaurentRing)
  simp only [linearNewtonDelta_apply_coe]
  have he : (fun k => ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • (x k (f ∘ j.succAbove) : LaurentRing)) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ j.val • (fun k => (x k (f ∘ j.succAbove) : LaurentRing)) := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply]
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun j _ => map_zsmul (relaxedPoleDifferentialAddHom P) _ _

private def Row (p : ℕ) : ℕ → Type
  | 0 => FourRow p
  | 1 => FiveRow p
  | _ + 2 => PUnit

local instance rowGroup (p q : ℕ) : AddCommGroup (Row p q) := by
  cases q with
  | zero => exact inferInstanceAs (AddCommGroup (FourRow p))
  | succ q =>
    cases q with
    | zero => exact inferInstanceAs (AddCommGroup (FiveRow p))
    | succ q => exact inferInstanceAs (AddCommGroup PUnit)

local instance rowModule (p q : ℕ) : Module ℤ (Row p q) := by
  cases q with
  | zero => exact inferInstanceAs (Module ℤ (FourRow p))
  | succ q =>
    cases q with
    | zero => exact inferInstanceAs (Module ℤ (FiveRow p))
    | succ q => exact inferInstanceAs (Module ℤ PUnit)

private def dH (p : ℕ) : ∀ q, Row p q →ₗ[ℤ] Row (p+1) q
  | 0 => fourH p
  | 1 => fiveH p
  | _ + 2 => 0

private def dV (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p) (p : ℕ) :
    ∀ q, Row p q →ₗ[ℤ] Row p (q+1)
  | 0 => vertical P hP p
  | _ + 1 => 0

def relaxedPoleCech (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p) :
    KBicomplex ℤ where
  obj := Row
  dH := dH
  dV := dV P hP
  dH_dH p q := by
    match q with
    | 0 =>
      apply LinearMap.ext
      intro x
      funext k
      exact horizontal_square (simplePoleHeight k) p (x k)
    | 1 =>
      apply LinearMap.ext
      exact horizontal_square doublePoleHeight p
    | q + 2 => exact LinearMap.zero_comp _
  dV_dV p q := by
    cases q <;> exact LinearMap.zero_comp _
  comm p q := by
    cases q with
    | zero => exact vertical_comm P hP p
    | succ q =>
      change (0 : Row (p+1) (q+1) →ₗ[ℤ] Row (p+1) (q+2)).comp _ = _
      rw [LinearMap.zero_comp]
      exact (LinearMap.comp_zero _).symm

/-- Every class in degree five of the actual two-row Čech model
can be represented by a double-pole coefficient in Čech degree zero. -/
theorem relaxedPoleCech_lastTermRepresentative (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (x : (relaxedPoleCech P hP).totObj 1) (hx : (relaxedPoleCech P hP).totD 1 x = 0) :
    ∃ (a : FiveRow 0) (b : (relaxedPoleCech P hP).totObj 0),
      fiveH 0 a = 0 ∧ x - (relaxedPoleCech P hP).totD 0 b =
        (relaxedPoleCech P hP).totSingle (n := 1) (p₀ := 0) (q₀ := 1) rfl a := by
  have hExact (z : FourRow 1) (hz : fourH 1 z = 0) :
      ∃ w : FourRow 0, fourH 0 w = z := by
    have hk (k : Fin 5) : linearNewtonDelta (simplePoleHeight k) 1 (z k) = 0 :=
      congrFun hz k
    have he (k : Fin 5) := linearNewtonCech_exact_of_native (simplePoleHeight k) 0
      (simplePole_nativeCech_H1_exact k)
    choose w hw using fun k => (he k (z k)).mp (hk k)
    exact ⟨w,funext hw⟩
  obtain ⟨a,b,ha,_,hEq⟩ := Mumford.HodgeComputerComparison.firstDegree_lastTermRepresentative
    (relaxedPoleCech P hP) hExact x hx
  exact ⟨a,b,ha,hEq⟩

private theorem fiveH_zero_chart_independent (a : FiveRow 0) (ha : fiveH 0 a = 0) (j : Fin 29) :
    (a ![j] : LaurentRing) = a ![0] := by
  have hd : (linearNewtonDelta doublePoleHeight 0 a ![0,j] : LaurentRing) = 0 :=
    congrArg (fun b : FiveRow 1 => (b ![0,j] : LaurentRing)) ha
  rw [linearNewtonDelta_apply_coe,Fin.sum_univ_two] at hd
  have h₀ : ![(0 : Fin 29),j] ∘ (0 : Fin 2).succAbove = ![j] := by
    funext i
    fin_cases i
    rfl
  have h₁ : ![(0 : Fin 29),j] ∘ (1 : Fin 2).succAbove = ![0] := by
    funext i
    fin_cases i
    rfl
  rw [h₀,h₁] at hd
  simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_one_zsmul,
    ← sub_eq_add_neg,sub_eq_zero] using hd

/-- A Čech-degree-zero cocycle of the last row gives a single
polynomial numerator, with zero constant coefficient. -/
theorem exists_relaxedPoleCech_centreVanishingNumerator (a : FiveRow 0) (ha : fiveH 0 a = 0) :
    ∃ N : NewtonAmbientRing, N.coeff 0 = 0 ∧ ∀ f : Fin 1 → Fin 29,
      (a f : LaurentRing) = ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound 5) * N) := by
  let g := (a ![0] : LaurentRing).coeff
  have hg (u : LatticeCharacter) (hu : u ∈ g.support) (p : Fin 11) :
      RayHeight.heightThreshold doublePoleHeight p ≤ characterPairing u p := by
    have hCover (t : Fin 11) : ∃ j, t ∈ (maximalFace j).val := by
      revert t
      decide
    obtain ⟨j,hj⟩ := hCover p
    have hBound := (rayHeightLaurentSubmodule_mem doublePoleHeight (tupleFace 0 ![j])
      (a ![j] : LaurentRing)).mp (a ![j]).property
    rw [fiveH_zero_chart_independent a ha j] at hBound
    exact hBound u hu p hj
  obtain ⟨s,hs⟩ := (exists_globalCoefficientWithExpansion_iff doublePoleHeight g).mpr hg
  obtain ⟨N,hN,hEq⟩ := exists_doublePoleCentreVanishingNumerator s
  refine ⟨N,hN,fun f => ?_⟩
  have hf : ![f 0] = f := by
    funext i
    fin_cases i
    rfl
  apply AddMonoidAlgebra.coeff_injective
  rw [← hf,fiveH_zero_chart_independent a ha (f 0)]
  exact (hs 0).symm.trans (hEq 0)

/-- Every degree-five cocycle for a corrected Newton equation is
cohomologous to a global double-pole form whose numerator vanishes
at the centre. The representative uses one polynomial on all charts. -/
theorem exists_correctedNewtonPoleCech_representative
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i) :
    let P := ambientToLaurent (MvPolynomial.rename variableIndex (normalizedLocalPolynomial κ δ f + G))
    let B := relaxedPoleCech P (normalizedEquation_laurentSupport κ δ f hκ ht G hG)
    ∀ (x : B.totObj 1), B.totD 1 x = 0 →
      ∃ (a : FiveRow 0) (b : B.totObj 0) (N : NewtonAmbientRing),
        N.coeff 0 = 0 ∧ (∀ g : Fin 1 → Fin 29,
          (a g : LaurentRing) = ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound 5) * N)) ∧
        x - B.totD 0 b = B.totSingle (n := 1) (p₀ := 0) (q₀ := 1) rfl a := by
  intro P B x hx
  obtain ⟨a,b,ha,he⟩ := relaxedPoleCech_lastTermRepresentative P
    (normalizedEquation_laurentSupport κ δ f hκ ht G hG) x hx
  obtain ⟨N,hN,hcharts⟩ := exists_relaxedPoleCech_centreVanishingNumerator a ha
  exact ⟨a,b,N,hN,hcharts,he⟩

private def strictFourToRelaxed (P : LaurentRing) (n : ℕ) (s : strictLogCechFour P n) :
    FourRow n :=
  fun k => nativeToLinearNewtonCochain (simplePoleHeight k) n (s.val.1 k)

private def strictFiveToRelaxed (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (n : ℕ) (s : SimpleFiveCech n) : FiveRow n :=
  nativeToLinearNewtonCochain doublePoleHeight n (strictLogCech_toRelaxedFive P hP n s)

private theorem strictVertical_toRelaxed (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (n : ℕ) (s : strictLogCechFour P n) :
    strictFiveToRelaxed P hP n (actualStrictLogCechDifferential P n s) =
      vertical P hP n (strictFourToRelaxed P n s) := by
  funext f
  apply Subtype.ext
  exact strictLogCech_relaxedFive_after_differential P hP n s f

def strictLogDegreeFiveImage (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (z : strictLogCechFour P 1) (w : SimpleFiveCech 0) : (relaxedPoleCech P hP).totObj 1 :=
  (relaxedPoleCech P hP).totSingle (n := 1) (p₀ := 1) (q₀ := 0) rfl
      (strictFourToRelaxed P 1 z) +
    (relaxedPoleCech P hP).totSingle (n := 1) (p₀ := 0) (q₀ := 1) rfl
      (strictFiveToRelaxed P hP 0 w)

/-- The two components of a strict logarithmic Čech cocycle map to a
cocycle in the relaxed complex used for the polynomial representatives. -/
theorem strictLogDegreeFiveImage_closed (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (z : strictLogCechFour P 1) (w : SimpleFiveCech 0)
    (hz : ∀ k, abelianCechDelta _ _ 1 (z.val.1 k) = 0)
    (hw : abelianCechDelta _ _ 0 w = actualStrictLogCechDifferential P 1 z) :
    (relaxedPoleCech P hP).totD 1 (strictLogDegreeFiveImage P hP z w) = 0 := by
  let B := relaxedPoleCech P hP
  let x := strictLogDegreeFiveImage P hP z w
  have h10 : x 1 0 ⟨rfl⟩ = strictFourToRelaxed P 1 z := by
    change B.totSingle (p₀ := 1) (q₀ := 0) rfl (strictFourToRelaxed P 1 z) 1 0 ⟨rfl⟩ +
      B.totSingle (p₀ := 0) (q₀ := 1) rfl (strictFiveToRelaxed P hP 0 w) 1 0 ⟨rfl⟩ = _
    rw [B.totSingle_self, B.totSingle_ne_p _ _ _ (by decide : (1 : ℕ) ≠ 0), add_zero]
  have h01 : x 0 1 ⟨rfl⟩ = strictFiveToRelaxed P hP 0 w := by
    change B.totSingle (p₀ := 1) (q₀ := 0) rfl (strictFourToRelaxed P 1 z) 0 1 ⟨rfl⟩ +
      B.totSingle (p₀ := 0) (q₀ := 1) rfl (strictFiveToRelaxed P hP 0 w) 0 1 ⟨rfl⟩ = _
    rw [B.totSingle_self, B.totSingle_ne_p _ _ _ (by decide : (0 : ℕ) ≠ 1), zero_add]
  have hH : fourH 1 (strictFourToRelaxed P 1 z) = 0 := by
    funext k
    change linearNewtonDelta (simplePoleHeight k) 1
      (nativeToLinearNewtonCochain (simplePoleHeight k) 1 (z.val.1 k)) = 0
    rw [← nativeToLinearNewtonCochain_delta, hz k, map_zero]
  have hV : fiveH 0 (strictFiveToRelaxed P hP 0 w) =
      vertical P hP 1 (strictFourToRelaxed P 1 z) := by
    change linearNewtonDelta doublePoleHeight 0
      (nativeToLinearNewtonCochain doublePoleHeight 0 (strictLogCech_toRelaxedFive P hP 0 w)) = _
    rw [← nativeToLinearNewtonCochain_delta, strictLogCech_toRelaxedFive_delta, hw]
    exact strictVertical_toRelaxed P hP 1 z
  change B.totD 1 x = 0
  funext p q h
  have hpq : p + q = 2 := h.down
  have hp : p ≤ 2 := by omega
  have hq : q ≤ 2 := by omega
  interval_cases p <;> interval_cases q <;> try omega
  · rw [B.totD_zero_succ]
    rfl
  · rw [B.totD_succ_succ, h10, h01]
    change fiveH 0 (strictFiveToRelaxed P hP 0 w) +
      (-1 : ℤ) ^ 1 • vertical P hP 1 (strictFourToRelaxed P 1 z) = 0
    rw [hV, pow_one, neg_one_zsmul, add_neg_cancel]
  · rw [B.totD_succ_zero, h10]
    exact hH

/-- A closed strict logarithmic cochain has a representative for its
relaxed image with one centre-vanishing numerator on all Newton charts. -/
theorem exists_strictLogDegreeFive_representative (P : LaurentRing)
    (hP : ∀ u ∈ P.coeff.support, ∀ p, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (z : strictLogCechFour P 1) (w : SimpleFiveCech 0)
    (hz : ∀ k, abelianCechDelta _ _ 1 (z.val.1 k) = 0)
    (hw : abelianCechDelta _ _ 0 w = actualStrictLogCechDifferential P 1 z) :
    let B := relaxedPoleCech P hP
    ∃ (a : FiveRow 0) (b : B.totObj 0) (N : NewtonAmbientRing),
      N.coeff 0 = 0 ∧ (∀ f : Fin 1 → Fin 29,
        (a f : LaurentRing) = ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound 5) * N)) ∧
      strictLogDegreeFiveImage P hP z w - B.totD 0 b =
        B.totSingle (n := 1) (p₀ := 0) (q₀ := 1) rfl a := by
  obtain ⟨a,b,ha,h⟩ := relaxedPoleCech_lastTermRepresentative P hP _
    (strictLogDegreeFiveImage_closed P hP z w hz hw)
  obtain ⟨N,hN,hCharts⟩ := exists_relaxedPoleCech_centreVanishingNumerator a ha
  exact ⟨a,b,N,hN,hCharts,h⟩

#print axioms relaxedPoleCech_lastTermRepresentative
#print axioms exists_relaxedPoleCech_centreVanishingNumerator
#print axioms exists_correctedNewtonPoleCech_representative
#print axioms strictLogDegreeFiveImage_closed
#print axioms exists_strictLogDegreeFive_representative

end
end MumfordHodgeComputer.CubicRelaxedPoleCech
