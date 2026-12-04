import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.Naturality
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.MultiplicationPeriods
import OAI.AlgebraicGeometry.ComplexMultiplication.KnownAlgebraicity

/-! Faithfulness of the actual abelian `H¹` realization used in Section 3.
The rational Betti map is the dual of the period map on the actual torus.
-/

namespace Mumford

open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open scoped CategoryTheory.MonObj

noncomputable section

private theorem h1Pullback_period {A B : AbelianVariety}
    (f : A.toOver ⟶ B.toOver) [IsMonHom f] (c : B.variety.rationalCohomology 1) :
    HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods A (AbelianVariety.h1Pullback f c) =
      (HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods B c).comp
        (IntegralMaps.IntrinsicLinearMaps.rationalLift f) :=
  Naturality.IntrinsicRationalPeriods.nativeH1Periods_naturality f c

/-- Pullback on rational Betti `H¹` determines an algebraic group homomorphism. -/
theorem h1Pullback_faithful {A B : AbelianVariety}
    (f g : A.toOver ⟶ B.toOver) [IsMonHom f] [IsMonHom g]
    (h : AbelianVariety.h1Pullback f = AbelianVariety.h1Pullback g) : f = g := by
  apply IntegralMaps.IntrinsicLinearMaps.rationalLift_faithful
  apply LinearMap.ext
  intro v
  apply Module.eval_apply_injective ℚ
  apply LinearMap.ext
  intro φ
  obtain ⟨c, rfl⟩ := (HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods B).surjective φ
  change HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods B c
      (IntegralMaps.IntrinsicLinearMaps.rationalLift f v) =
    HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods B c
      (IntegralMaps.IntrinsicLinearMaps.rationalLift g v)
  exact DFunLike.congr_fun ((h1Pullback_period f c).symm.trans
    ((congrArg (HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods A)
      (DFunLike.congr_fun h c)).trans (h1Pullback_period g c))) v

/-- The sum of two algebraic group homomorphisms acts by the sum on `H¹`. -/
theorem h1Pullback_pointwiseMul {A B : AbelianVariety}
    (f g : A.toOver ⟶ B.toOver) [IsMonHom f] [IsMonHom g] :
    AbelianVariety.h1Pullback (f * g) = AbelianVariety.h1Pullback f + AbelianVariety.h1Pullback g := by
  let _ := Maps.IntrinsicLinearMaps.nativeMul_isMonHom f g
  apply LinearMap.ext
  intro c
  apply (HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods A).injective
  rw [h1Pullback_period, LinearMap.add_apply, map_add, h1Pullback_period, h1Pullback_period]
  apply LinearMap.ext
  intro v
  have hv : IntegralMaps.IntrinsicLinearMaps.rationalLift (f * g) v =
      IntegralMaps.IntrinsicLinearMaps.rationalLift f v + IntegralMaps.IntrinsicLinearMaps.rationalLift g v := by
    apply Subtype.ext
    exact LinearMap.congr_fun (Maps.IntrinsicLinearMaps.linearLift_add f g) v.val
  simp only [LinearMap.comp_apply, LinearMap.add_apply, hv, map_add]

/-- Pullback is contravariant for composition of algebraic group homomorphisms. -/
theorem h1Pullback_comp {A B C : AbelianVariety}
    (f : A.toOver ⟶ B.toOver) (g : B.toOver ⟶ C.toOver) [IsMonHom f] [IsMonHom g] :
    AbelianVariety.h1Pullback (f ≫ g) = (AbelianVariety.h1Pullback f).comp (AbelianVariety.h1Pullback g) := by
  apply LinearMap.ext
  intro c
  apply (HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods A).injective
  rw [h1Pullback_period, IntegralMaps.IntrinsicLinearMaps.rationalLift_comp, LinearMap.comp_apply,
    h1Pullback_period, h1Pullback_period]
  rfl

theorem h1Pullback_id (A : AbelianVariety) : AbelianVariety.h1Pullback (𝟙 A.toOver) = LinearMap.id := by
  apply LinearMap.ext
  intro c
  apply (HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods A).injective
  rw [h1Pullback_period, LinearMap.id_apply, IntegralMaps.IntrinsicLinearMaps.rationalLift_id,
    LinearMap.comp_id]

/-- Pointwise integer multiplication of a group homomorphism has the expected Betti action. -/
theorem h1Pullback_pointwisePow {A B : AbelianVariety}
    (f : A.toOver ⟶ B.toOver) [IsMonHom f] (n : ℕ) :
    AbelianVariety.h1Pullback (f ^ n) = n • AbelianVariety.h1Pullback f := by
  let _ := MultiplicationPeriods.IntrinsicLinearMaps.nativePow_isMonHom f n
  apply LinearMap.ext
  intro c
  apply (HomologyPeriods.IntrinsicRationalPeriods.nativeH1Periods A).injective
  rw [h1Pullback_period, MultiplicationPeriods.IntrinsicLinearMaps.rationalLift_pow]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, LinearMap.smul_apply, map_smul]
  rw [h1Pullback_period]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]

/-- Equal normalized Betti maps give equal group morphisms after multiplying denominators. -/
theorem h1Pullback_clearDenominators {A B : AbelianVariety}
    (f g : A.toOver ⟶ B.toOver) [IsMonHom f] [IsMonHom g] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (h : (m : ℚ)⁻¹ • AbelianVariety.h1Pullback f = (n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) :
    f ^ n = g ^ m := by
  let _ := MultiplicationPeriods.IntrinsicLinearMaps.nativePow_isMonHom f n
  let _ := MultiplicationPeriods.IntrinsicLinearMaps.nativePow_isMonHom g m
  apply h1Pullback_faithful
  rw [h1Pullback_pointwisePow, h1Pullback_pointwisePow, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm' : (m : ℚ) * (n : ℚ) * (m : ℚ)⁻¹ = n := by
    rw [mul_comm (m : ℚ) (n : ℚ), mul_assoc, mul_inv_cancel₀ hm0, mul_one]
  have hn' : (m : ℚ) * (n : ℚ) * (n : ℚ)⁻¹ = m := by
    rw [mul_assoc, mul_inv_cancel₀ hn0, mul_one]
  simpa only [smul_smul, hm', hn'] using congrArg (fun u => ((m : ℚ) * (n : ℚ)) • u) h

/-- A normalized retraction on `H¹` gives the stated algebraic retraction up to isogeny. -/
theorem h1Pullback_retraction {A B : AbelianVariety}
    (f : A.toOver ⟶ B.toOver) (g : B.toOver ⟶ A.toOver) [IsMonHom f] [IsMonHom g]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g).comp
      ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) = LinearMap.id) :
    g ≫ f = (𝟙 B.toOver) ^ (m * n) := by
  have h' : ((m * n : ℕ) : ℚ)⁻¹ • AbelianVariety.h1Pullback (g ≫ f) =
      ((1 : ℕ) : ℚ)⁻¹ • AbelianVariety.h1Pullback (𝟙 B.toOver) := by
    rw [h1Pullback_id, Nat.cast_one, inv_one, one_smul]
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul] at h
    simpa only [Nat.cast_mul, mul_inv_rev, h1Pullback_comp] using h
  simpa only [pow_one] using h1Pullback_clearDenominators (g ≫ f) (𝟙 B.toOver)
    (Nat.mul_pos hm hn) Nat.one_pos h'

#print axioms h1Pullback_faithful
#print axioms h1Pullback_clearDenominators
#print axioms h1Pullback_retraction

end

end Mumford
