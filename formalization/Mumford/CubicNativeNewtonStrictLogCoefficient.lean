import Mumford.CubicNativeNewtonCommonRestriction
import Mumford.CubicNewtonStrictLogCech
import Mumford.CubicToricRelaxedPoleDifferential
import Mumford.CubicNativeLogToRelaxed
import Mumford.CubicLogObstructionAlgEquiv

/-! The actual four-form numerator and its simple-top derivative supply
the strict logarithmic Čech data in the common Laurent coordinates. -/

namespace Mumford.Cubic.Toric

open CategoryTheory KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem formsMap_normalWedge {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A →ₐ[ℂ] B) (q : ℕ) (t : A) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    formsMap (CommAlgCat.ofHom e) (q+1) (logNumeratorMap q t w) =
      logNumeratorMap q (e t) (formsMap (CommAlgCat.ofHom e) q w) := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  have h (d : ℕ) (v : ⋀[A]^d Ω[A⁄ℂ]) :
      coefficientExteriorMap ℂ A B d v = formsMap (CommAlgCat.ofHom e) d v :=
    LinearMap.congr_fun (coefficientExteriorMap_restrict A B d) v
  rw [← h (q+1), ← h q]
  change coefficientExteriorMap ℂ A B (q+1) (logNumeratorMap q t w) =
    logNumeratorMap q (algebraMap A B t) (coefficientExteriorMap ℂ A B q w)
  exact LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B) q t) w

/-- On a Newton chart, the common Laurent numerator of the relaxed
differential equals the equation times the common Laurent numerator
of the native logarithmic differential. This keeps the original
boundary and the local strict equation in their own frames. -/
theorem nativeLogDifferential_relaxedLaurentCoefficient
    {A B ι : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] [Fintype ι] [LinearOrder ι]
    (e : LaurentRing ≃ₐ[ℂ] B) (b : Basis ι A Ω[A⁄ℂ])
    (g t : A) (hg : IsRegular g) (ht : IsRegular t)
    (hT : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hG : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (w : logNumeratorLattice (K := ℂ) 4 (g*t))
    (u : Bˣ) (hu : u.val = algebraMap A B t) (m : B)
    (F : LaurentRing) (Z : Fin 5 → LaurentRing) (Y : LaurentRing)
    (hF : e F = m * algebraMap A B g)
    (hZ : formsMap (CommAlgCat.ofHom e.toAlgHom) 4 (coefficientLaurentFour Z) =
      m • (u⁻¹.val • coefficientExteriorMap ℂ A B 4 w.val))
    (hY : formsMap (CommAlgCat.ofHom e.toAlgHom) 5 (intrinsicLaurentTop Y) =
      m • (u⁻¹.val • coefficientExteriorMap ℂ A B 5
        (nativeLogDifferential b 4 (g*t) (hg.mul ht) w).val)) :
    relaxedPoleDifferentialCoefficient F Z = F * Y := by
  let E := CommAlgCat.ofHom e.toAlgHom
  let W := strictLogToRelaxed b 4 g t hT hG 0 w
  let d := nativeLogDifferential b 4 (g*t) (hg.mul ht) w
  have hW : W.val = w.val := by
    change (g^0) • w.val = _
    rw [pow_zero, one_smul]
  have hDiff : (nativeRelaxedDifferential b 4 g t ht W).val = g • d.val := by
    have h := congrArg Subtype.val (strictLogToRelaxed_differential b 4 g t hg ht hT hG w)
    change _ = (g^1) • d.val at h
    simpa only [pow_one] using h
  have hNative := nativeRelaxedDifferential_commonNumerator b 4 g t ht u hu m W
  dsimp only at hNative
  rw [hW, hDiff, map_smul (coefficientExteriorMap ℂ A B 5), ← algebraMap_smul B g] at hNative
  have hCommon := congrArg (formsMap E 5) (nativeRelaxedDifferentialNumerator_coefficient F Z)
  rw [map_sub, formsMap_smul, ← nativeExteriorDerivative_natural, formsMap_normalWedge, hZ] at hCommon
  change e F • nativeExteriorDerivative B 4 (m • (u⁻¹.val • coefficientExteriorMap ℂ A B 4 w.val)) -
    logNumeratorMap 4 (e F) (m • (u⁻¹.val • coefficientExteriorMap ℂ A B 4 w.val)) = _ at hCommon
  rw [hF] at hCommon
  have hScale : formsMap E 5 (intrinsicLaurentTop (F * Y)) =
      (e F) • formsMap E 5 (intrinsicLaurentTop Y) := by
    change formsMap E 5 ((F * Y) • _) = e F • formsMap E 5 (Y • _)
    rw [mul_smul, formsMap_smul]
    rfl
  apply intrinsicLaurentTop_injective
  apply (exteriorFormsEquivOfAlgEquiv e 5).injective
  change formsMap E 5 (intrinsicLaurentTop (relaxedPoleDifferentialCoefficient F Z)) =
    formsMap E 5 (intrinsicLaurentTop (F * Y))
  rw [← hCommon, hNative, hScale, hF, hY]
  simp only [smul_smul]
  rw [show m ^ 2 * (u⁻¹.val * algebraMap A B g) =
      m * algebraMap A B g * (m * u⁻¹.val) by ring]

#print axioms nativeLogDifferential_relaxedLaurentCoefficient

end
end Mumford.Cubic.Toric
