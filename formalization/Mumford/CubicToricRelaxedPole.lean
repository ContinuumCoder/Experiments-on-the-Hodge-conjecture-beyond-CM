import Mumford.CubicToricPrincipalCohomology
import Mumford.CubicToricCechSections
import Mumford.CubicToricGlobalCoefficientSections
import Mumford.CubicToricOrdinaryDifferential

/-! On the Newton modification the four-form numerator permits one
strict pole, and the volume numerator permits two. Only the exceptional
divisor is logarithmic. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MvPolynomial
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

noncomputable section
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

def simplePoleHeight (k : Fin 5) (p : Fin 11) : ℕ :=
  rayMinimum p + oldBoundaryOffset k p

theorem simplePoleHeight_cast (k : Fin 5) (p : Fin 11) :
    RayHeight.heightThreshold (simplePoleHeight k) p = rayThreshold k p := by
  simp [RayHeight.heightThreshold,simplePoleHeight,rayThreshold]

abbrev simplePoleCoefficient (k : Fin 5) :=
  RayHeight.witnessToricCoefficientModule (simplePoleHeight k)

theorem simplePole_nativeCech_H1_exact (k : Fin 5)
    (c : NativeNewtonCochain (simplePoleHeight k) 1)
    (hc : abelianCechDelta _ _ 1 c = 0) :
    ∃ b : NativeNewtonCochain (simplePoleHeight k) 0, abelianCechDelta _ _ 0 b = c := by
  apply rayHeight_nativeCech_H1_exact (simplePoleHeight k) _ c hc
  intro e he hClosed
  obtain ⟨f,hf,hDiff⟩ := laurentCech_H1_exact k e (fun u a b h => by
    classical
    unfold overlapAllowsCharacter at h
    push_neg at h
    obtain ⟨p,hp,hBoth⟩ := h
    exact he u a b p (by simpa only [characterBadRay,simplePoleHeight_cast] using hp) hBoth.1 hBoth.2)
      (fun u a b d _ => DFunLike.congr_fun (hClosed a b d) u)
  exact ⟨f,fun u a p hp ha =>
    hf u a (fun h => h p (by simpa only [characterBadRay,simplePoleHeight_cast] using hp) ha),hDiff⟩

theorem witnessToricSimplePoleCoefficient_H1_zero (k : Fin 5) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology witnessNewtonScheme) 1).obj
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (simplePoleCoefficient k))) :=
  witnessToricCoefficient_H1_zero_of_native_exact (simplePoleHeight k) (simplePole_nativeCech_H1_exact k)

theorem witnessSimplePole_principalNewtonCech_H1 (k : Fin 5) (r : NewtonAmbientRing) :
    Function.Exact (newtonOpenDelta (simplePoleHeight k) (newtonPrincipalCover r) 0)
      (newtonOpenDelta (simplePoleHeight k) (newtonPrincipalCover r) 1) := by
  apply newtonOpenCech_principal_exact
  intro c
  rw [newtonOpenDelta_apply]
  constructor
  · intro hc
    obtain ⟨b,hb⟩ := simplePole_nativeCech_H1_exact k c hc
    refine ⟨b,?_⟩
    rw [newtonOpenDelta_apply]
    exact hb
  · rintro ⟨b,rfl⟩
    rw [newtonOpenDelta_apply]
    exact nativeNewtonDelta_square _ 0 b

theorem witnessSimplePole_principalNewton_H1_zero (k : Fin 5) (r : NewtonAmbientRing) :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology (PrincipalNewtonScheme r)) 1).obj
      ((SheafOfModules.toSheaf (PrincipalNewtonScheme r).ringCatSheaf).obj
        (principalNewtonHeightModule (simplePoleHeight k) r))) :=
  witness_principalNewton_cohomology (simplePoleHeight k) r 0 (witnessSimplePole_principalNewtonCech_H1 k r)

def doublePoleHeight (p : Fin 11) : ℕ := 2 * rayMinimum p + zeroPoleHeight 5 p

abbrev doublePoleCoefficient := RayHeight.witnessToricCoefficientModule doublePoleHeight

private abbrev B : LatticeCharacter := ordinaryCoefficientBound 5

private theorem oldRay_doublePoleHeight (p : Fin 11) (hp : p.val < 5) :
    RayHeight.heightThreshold doublePoleHeight p = zeroPoleThreshold 5 p := by
  rw [← zeroPoleHeight_cast]
  have h : rayMinimum p = 0 := by
    revert p
    decide
  simp [RayHeight.heightThreshold,doublePoleHeight,h]

private theorem doublePoleHeight_le_pairing_plus_one (p : Fin 11) (hp : 5 ≤ p.val) :
    RayHeight.heightThreshold doublePoleHeight p ≤ characterPairing B p + 1 := by
  revert p
  decide

private theorem doublePoleHeight_ray_five :
    characterPairing B 5 + 1 = RayHeight.heightThreshold doublePoleHeight 5 := by
  decide

/-- The volume factor makes the five original exponents positive.
The exceptional ray `(2,2,1,1,1)` rules out the constant monomial
after this factor is removed. -/
theorem doublePole_globalCharacter_iff (u : LatticeCharacter) :
    (∀ p, RayHeight.heightThreshold doublePoleHeight p ≤ characterPairing u p) ↔
      (∀ i, B i ≤ u i) ∧ u ≠ B := by
  constructor
  · intro h
    have hOld (p : Fin 11) : zeroPoleThreshold 5 p ≤ characterPairing u p := by
      rw [← zeroPoleHeight_cast]
      exact le_trans (by
        change (zeroPoleHeight 5 p : ℤ) ≤ ((2 * rayMinimum p + zeroPoleHeight 5 p : ℕ) : ℤ)
        exact_mod_cast Nat.le_add_left (zeroPoleHeight 5 p) (2 * rayMinimum p)) (h p)
    refine ⟨(zeroPole_globalCharacter_iff u 5).mp hOld,?_⟩
    rintro rfl
    have h₅ := h 5
    rw [← doublePoleHeight_ray_five] at h₅
    omega
  · rintro ⟨hOld,hOther⟩ p
    by_cases hp : p.val < 5
    · rw [oldRay_doublePoleHeight p hp]
      exact (zeroPole_globalCharacter_iff u 5).mpr hOld p
    obtain ⟨i,hi⟩ : ∃ i, B i < u i := by
      by_contra! h
      exact hOther (funext fun i => le_antisymm (h i) (hOld i))
    have hlt : characterPairing B p < characterPairing u p := by
      apply Finset.sum_lt_sum
      · exact fun j _ => mul_le_mul_of_nonneg_right (hOld j) (Int.natCast_nonneg _)
      · exact ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_right hi
          (by exact_mod_cast noncoordinate_ray_positive p (by omega) i)⟩
    exact (doublePoleHeight_le_pairing_plus_one p (by omega)).trans (by omega)

/-- Global coefficient sections of the relaxed degree-five term have
an ordinary polynomial numerator vanishing at the Newton centre. -/
theorem exists_doublePoleCentreVanishingNumerator (s : Γ(doublePoleCoefficient, ⊤)) :
    ∃ P : NewtonAmbientRing, P.coeff 0 = 0 ∧ ∀ a : Fin 29,
      RayHeight.toricCoefficientSectionExpansion doublePoleHeight (maximalFace a)
        (doublePoleCoefficient.presheaf.map
          (homOfLE (le_top : openFace (maximalFace a) ≤ ⊤)).op s) =
      (ambientToLaurent (ambientCharacterMonomial B * P)).coeff := by
  let g := RayHeight.toricCoefficientSectionExpansion doublePoleHeight (maximalFace 0)
    (doublePoleCoefficient.presheaf.map (homOfLE (le_top : openFace (maximalFace 0) ≤ ⊤)).op s)
  have hs (a : Fin 29) : RayHeight.toricCoefficientSectionExpansion doublePoleHeight (maximalFace a)
      (doublePoleCoefficient.presheaf.map (homOfLE (le_top : openFace (maximalFace a) ≤ ⊤)).op s) = g :=
    globalCoefficientExpansion_chart_independent doublePoleHeight s a 0
  have hg (u : LatticeCharacter) (hu : u ∈ g.support) := (doublePole_globalCharacter_iff u).mp
    ((exists_globalCoefficientWithExpansion_iff doublePoleHeight g).mp ⟨s,hs⟩ u hu)
  obtain ⟨P,hP⟩ := exists_ordinaryCoefficientPolynomial 5 g (fun u hu => (hg u hu).1)
  have hB : g B = 0 := by
    apply Finsupp.notMem_support_iff.mp
    exact fun h => (hg B h).2 rfl
  have hconst : (ambientToLaurent (ambientCharacterMonomial B * P)).coeff B = P.coeff 0 := by
    have hBn (i : Fin 5) : 0 ≤ B i := by
      unfold B ordinaryCoefficientBound
      split <;> norm_num
    rw [map_mul,ambientToLaurent_characterMonomial B hBn]
    conv_lhs => rw [P.as_sum]
    simp only [map_sum,Finset.mul_sum,AddMonoidAlgebra.coeff_sum,ambientToLaurent_monomial,
      AddMonoidAlgebra.single_mul_single,one_mul]
    change Finsupp.applyAddHom B (∑ d ∈ P.support,
      (AddMonoidAlgebra.single (B + integerCharacterOfExponents d) (P.coeff d) : LaurentRing).coeff) = _
    rw [map_sum]
    have hZero (d : Fin 5 →₀ ℕ) : integerCharacterOfExponents d = 0 ↔ d = 0 := by
      constructor
      · intro hd
        ext i
        have hdi : (d i : ℤ) = 0 := congrFun hd i
        simpa only [Finsupp.zero_apply] using (Int.ofNat_eq_zero.mp hdi)
      · intro hd
        rw [hd,map_zero]
    classical
    have hSummand (d : Fin 5 →₀ ℕ) :
        (AddMonoidAlgebra.single (B + integerCharacterOfExponents d) (P.coeff d) : LaurentRing).coeff B =
          if d = 0 then P.coeff d else 0 := by
      by_cases hd : d = 0
      · subst d
        simp
      · have hne : B + integerCharacterOfExponents d ≠ B := by
          intro he
          exact hd ((hZero d).mp (add_left_cancel (he.trans (add_zero B).symm)))
        simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,hd,hne,Ne.symm hne]
    simp only [Finsupp.applyAddHom_apply,hSummand]
    by_cases h : (0 : Fin 5 →₀ ℕ) ∈ P.support
    · rw [Finset.sum_eq_single_of_mem 0 h (fun d _ hd => by simp [hd])]
      simp
    · rw [notMem_support_iff.mp h]
      apply Finset.sum_eq_zero
      intro d hd
      simp [show d ≠ 0 from fun e => h (e ▸ hd)]
  refine ⟨P,?_ ,fun a => (hs a).trans (congrArg AddMonoidAlgebra.coeff hP).symm⟩
  rw [← hconst,hP]
  exact hB

/-- A polynomial numerator vanishing at the centre gives a genuine
global section on the Newton modification with the strict double pole. -/
theorem exists_doublePoleSection_of_centreVanishing (P : NewtonAmbientRing) (hP : P.coeff 0 = 0) :
    ∃ s : Γ(doublePoleCoefficient, ⊤), ∀ a : Fin 29,
      RayHeight.toricCoefficientSectionExpansion doublePoleHeight (maximalFace a)
        (doublePoleCoefficient.presheaf.map
          (homOfLE (le_top : openFace (maximalFace a) ≤ ⊤)).op s) =
      (ambientToLaurent (ambientCharacterMonomial B * P)).coeff := by
  classical
  let g := (ambientToLaurent (ambientCharacterMonomial B * P)).coeff
  have hB (i : Fin 5) : 0 ≤ B i := by
    unfold B ordinaryCoefficientBound
    split <;> norm_num
  apply (exists_globalCoefficientWithExpansion_iff doublePoleHeight g).2
  intro u hu
  apply (doublePole_globalCharacter_iff u).2
  change u ∈ (ambientToLaurent (ambientCharacterMonomial B * P)).coeff.support at hu
  rw [map_mul,ambientToLaurent_characterMonomial B hB] at hu
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset (ambientToLaurent P) 1 B hu)
  change v ∈ (Finsupp.mapDomain integerCharacterOfExponents
    (show AddMonoidAlgebra ℂ (Fin 5 →₀ ℕ) from P).coeff).support at hv
  obtain ⟨d,hd,hdv⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
  rw [← he,← hdv]
  refine ⟨fun i => le_add_of_nonneg_right (Int.natCast_nonneg (d i)),?_⟩
  intro hEq
  have hZero : integerCharacterOfExponents d = 0 := add_left_cancel (hEq.trans (add_zero B).symm)
  have hdZero : d = 0 := by
    ext i
    have hi : (d i : ℤ) = 0 := congrFun hZero i
    simpa only [Finsupp.zero_apply] using (Int.ofNat_eq_zero.mp hi)
  exact (mem_support_iff.mp hd) (hdZero.symm ▸ hP)

#print axioms witnessToricSimplePoleCoefficient_H1_zero
#print axioms witnessSimplePole_principalNewtonCech_H1
#print axioms witnessSimplePole_principalNewton_H1_zero
#print axioms doublePole_globalCharacter_iff
#print axioms exists_doublePoleCentreVanishingNumerator
#print axioms exists_doublePoleSection_of_centreVanishing

end
end Mumford.Cubic.Toric
