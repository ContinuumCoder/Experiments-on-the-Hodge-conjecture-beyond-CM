import Mumford.CubicLogObstructionAlgEquiv
import Mumford.CubicLogInclusionDifferential
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

/-! Semilinear transport of the normalized numerator and of the
regular insertion under a change of affine coordinates. -/

namespace Mumford.Cubic

open CategoryTheory KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

theorem logNumeratorEquivOfAlgEquiv_smul (e : A ≃ₐ[ℂ] B) (q : ℕ) (t r : A)
    (v : (logNumeratorLattice (K := ℂ) q t).restrictScalars ℂ) :
    logNumeratorEquivOfAlgEquiv e q t (r • (show logNumeratorLattice (K := ℂ) q t from v)) =
      e r • (show logNumeratorLattice (K := ℂ) q (e t) from logNumeratorEquivOfAlgEquiv e q t v) := by
  apply Subtype.ext
  change formsMap (CommAlgCat.ofHom e.toAlgHom) q (r • v.val) = e r • formsMap (CommAlgCat.ofHom e.toAlgHom) q v.val
  exact formsMap_smul (CommAlgCat.ofHom e.toAlgHom) q r v.val

theorem logNumeratorEquivOfAlgEquiv_regular (e : A ≃ₐ[ℂ] B) (q : ℕ) (t : A)
    (v : ⋀[A]^q Ω[A⁄ℂ]) :
    logNumeratorEquivOfAlgEquiv e q t (regularLogNumerator q t v) =
      regularLogNumerator q (e t) (exteriorFormsEquivOfAlgEquiv e q v) := by
  apply Subtype.ext
  change formsMap (CommAlgCat.ofHom e.toAlgHom) q (t • v) = e t • formsMap (CommAlgCat.ofHom e.toAlgHom) q v
  exact formsMap_smul (CommAlgCat.ofHom e.toAlgHom) q t v

#print axioms logNumeratorEquivOfAlgEquiv_smul
#print axioms logNumeratorEquivOfAlgEquiv_regular

end
end Mumford.Cubic
