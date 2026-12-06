import Mumford.CubicNativeLogToRelaxed
import MumfordUpstream.CartierLogDifferentialTransitions

/-! The differential for one strict pole to two strict poles
commutes with affine restriction and both Cartier equation changes. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {A B ι κ : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

theorem nativeRelaxedDifferential_restrict_value [Algebra A B] [IsScalarTower ℂ A B]
    (b : Basis ι A Ω[A⁄ℂ]) (b' : Basis κ B Ω[B⁄ℂ]) (q : ℕ) (g t : A)
    (ht : IsRegular t) (htr : IsRegular (algebraMap A B t))
    (w : logNumeratorLattice (K := ℂ) q t) :
    coefficientExteriorMap ℂ A B (q+1) (nativeRelaxedDifferential b q g t ht w).val =
      (nativeRelaxedDifferential b' q (algebraMap A B g) (algebraMap A B t) htr
        (logNumeratorRestriction (K := ℂ) (B := B) q t w)).val := by
  let v := logNumeratorRestriction (K := ℂ) (B := B) q t w
  have hd : coefficientExteriorMap ℂ A B (q+1) (nativeLogDifferential b q t ht w).val =
      (nativeLogDifferential b' q (algebraMap A B t) htr v).val :=
    congrArg Subtype.val (nativeLogDifferential_restrict b b' q t ht htr w).symm
  have hW : coefficientExteriorMap ℂ A B (q+1) (logNumeratorMap q g w.val) =
      logNumeratorMap q (algebraMap A B g) v.val :=
    LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B) q g) w.val
  change coefficientExteriorMap ℂ A B (q+1)
    (g • (nativeLogDifferential b q t ht w).val - logNumeratorMap q g w.val) =
    (algebraMap A B g) • (nativeLogDifferential b' q (algebraMap A B t) htr v).val -
      logNumeratorMap q (algebraMap A B g) v.val
  rw [map_sub, map_smul, ← algebraMap_smul B, hd, hW]

theorem nativeRelaxedDifferential_changeStrict (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ)
    (a g t : A) (ht : IsRegular t) (w : logNumeratorLattice (K := ℂ) q t) :
    (nativeRelaxedDifferential b q (a*g) t ht (a • w)).val =
      a^2 • (nativeRelaxedDifferential b q g t ht w).val := by
  let Q := logNumeratorQuotient b q t ht
  have hQ : Q (a • w) = a • Q w := map_smul Q a w
  change (a*g) • (nativeExteriorDerivative A q (a • w.val) - Q (a • w)) -
    logNumeratorMap q (a*g) (a • w.val) =
    a^2 • (g • (nativeExteriorDerivative A q w.val - Q w) - logNumeratorMap q g w.val)
  rw [hQ, smul_sub, smul_sub g]
  have hCoeff : (a*g) • (a • Q w) = a^2 • (g • Q w) := by
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [hCoeff, sub_right_comm, nativeRelaxedNumerator_changeMonomial]
  simp only [smul_sub]
  abel

theorem nativeRelaxedDifferential_changeExceptional (b : Basis κ B Ω[B⁄ℂ]) (q : ℕ)
    (g : B) {r t : B} (u : Bˣ) (he : r = (u : B)*t) (hr : IsRegular r) (ht : IsRegular t)
    (w : logNumeratorLattice (K := ℂ) q r) (v : logNumeratorLattice (K := ℂ) q t)
    (hw : w.val = (u : B) • v.val) :
    (nativeRelaxedDifferential b q g r hr w).val =
      (u : B) • (nativeRelaxedDifferential b q g t ht v).val := by
  have hd := nativeLogDifferential_of_unitEquation b q u he hr ht w v hw
  change g • (nativeLogDifferential b q r hr w).val - logNumeratorMap q g w.val =
    (u : B) • (g • (nativeLogDifferential b q t ht v).val - logNumeratorMap q g v.val)
  rw [hd, hw, map_smul, smul_sub, smul_comm g (u : B)]

/-- The relaxed numerator transforms with two copies of the
strict equation unit and one copy of the exceptional equation unit. -/
theorem nativeRelaxedDifferential_restrict_units [Algebra A B] [IsScalarTower ℂ A B]
    (b : Basis ι A Ω[A⁄ℂ]) (b' : Basis κ B Ω[B⁄ℂ]) (q : ℕ) (g t : A)
    (g' t' : B) (a e : Bˣ) (hg : algebraMap A B g = (a : B)*g')
    (he : algebraMap A B t = (e : B)*t') (ht : IsRegular t) (ht' : IsRegular t')
    (w : logNumeratorLattice (K := ℂ) q t) (v : logNumeratorLattice (K := ℂ) q t')
    (hw : coefficientExteriorMap ℂ A B q w.val = (e : B) • ((a : B) • v.val)) :
    coefficientExteriorMap ℂ A B (q+1) (nativeRelaxedDifferential b q g t ht w).val =
      (e : B) • ((a : B)^2 • (nativeRelaxedDifferential b' q g' t' ht' v).val) := by
  have htr : IsRegular (algebraMap A B t) := by
    rw [he]
    exact e.isUnit.isRegular.mul ht'
  rw [nativeRelaxedDifferential_restrict_value b b' q g t ht htr w]
  rw [nativeRelaxedDifferential_changeExceptional b' q _ e he htr ht'
    (logNumeratorRestriction (K := ℂ) (B := B) q t w) ((a : B) • v) hw]
  rw [hg, nativeRelaxedDifferential_changeStrict]

#print axioms nativeRelaxedDifferential_restrict_units

end
end Mumford.Cubic
