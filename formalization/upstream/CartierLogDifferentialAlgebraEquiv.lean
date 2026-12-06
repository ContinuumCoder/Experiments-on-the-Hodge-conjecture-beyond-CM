import Mumford.CubicLogDifferentialRestriction
import Mumford.CubicLogObstructionAlgEquiv

/-! The native logarithmic derivative commutes with an algebra
isomorphism of normalized affine equations. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B ι κ : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

theorem nativeLogDifferential_algEquiv (e : A ≃ₐ[ℂ] B) (b : Basis ι A Ω[A⁄ℂ])
    (b' : Basis κ B Ω[B⁄ℂ]) (q : ℕ) (t : A) (ht : IsRegular t) (ht' : IsRegular (e t))
    (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogDifferential b' q (e t) ht' (logNumeratorEquivOfAlgEquiv e q t w) =
      logNumeratorEquivOfAlgEquiv e (q+1) t (nativeLogDifferential b q t ht w) := by
  let : Algebra A B := e.toRingHom.toAlgebra
  let : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun z => (e.commutes z).symm)
  have H (k : ℕ) (v : logNumeratorLattice (K := ℂ) k t) :
      logNumeratorRestriction (B := B) k t v = logNumeratorEquivOfAlgEquiv e k t v := by
    apply Subtype.ext
    change coefficientExteriorMap ℂ A B k v.val = exteriorFormsEquivOfAlgEquiv e k v.val
    exact LinearMap.congr_fun (coefficientExteriorMap_restrict A B k) v.val
  have h := nativeLogDifferential_restrict (B := B) b b' q t ht ht' w
  rwa [H,H] at h

#print axioms nativeLogDifferential_algEquiv

end
end Mumford.Cubic
