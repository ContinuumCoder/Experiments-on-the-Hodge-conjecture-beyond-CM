import Mumford.CubicToricPrincipalCohomology
import MumfordUpstream.LocalHigherDirectImage

/-! The first two higher direct images of the six zero-pole
coefficient sheaves under the proper Newton modification. -/

namespace MumfordUpstream.CubicToricHigherDirectImage

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.Cubic.Toric
open MumfordUpstream.LocalHigherDirectImage
open OAI.AlgebraicGeometry.SheafCohomology.Cech

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

abbrev coefficientSheaf (k : Fin 6) : TopCat.Sheaf AddCommGrpCat witnessNewtonScheme :=
  (SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (zeroPoleCoefficient k)

abbrev pushforward :
    TopCat.Sheaf AddCommGrpCat witnessNewtonScheme ⥤ TopCat.Sheaf AddCommGrpCat ambientNewtonSpace :=
  TopCat.Sheaf.pushforward AddCommGrpCat witnessNewtonToAmbient.base

private theorem restrictedCoefficientSheaf_eq (k : Fin 6) (r : NewtonAmbientRing) :
    (TopCatRestrict.TopCat.Sheaf.restrict AddCommGrpCat (NewtonPrincipalOpen r).isOpenEmbedding).obj
      (coefficientSheaf k) =
        (SheafOfModules.toSheaf (PrincipalNewtonScheme r).ringCatSheaf).obj (principalNewtonModule k r) :=
  rfl

theorem witnessZeroPole_higherDirectImage_one_zero (k : Fin 6) :
    IsZero ((pushforward.rightDerived 1).obj (coefficientSheaf k)) := by
  apply higherDirectImage_isZero_of_basis witnessNewtonToAmbient.base (coefficientSheaf k)
    PrimeSpectrum.isBasis_basic_opens 0
  rintro _ ⟨r,rfl⟩
  change Subsingleton (CategoryTheory.Sheaf.H
    ((TopCatRestrict.TopCat.Sheaf.restrict AddCommGrpCat (NewtonPrincipalOpen r).isOpenEmbedding).obj
      (coefficientSheaf k)) 1)
  rw [restrictedCoefficientSheaf_eq]
  exact AddCommGrpCat.isZero_iff_subsingleton.mp (witnessZeroPole_principalNewton_H1_zero k r)

theorem witnessZeroPole_higherDirectImage_two_zero (k : Fin 6) :
    IsZero ((pushforward.rightDerived 2).obj (coefficientSheaf k)) := by
  apply higherDirectImage_isZero_of_basis witnessNewtonToAmbient.base (coefficientSheaf k)
    PrimeSpectrum.isBasis_basic_opens 1
  rintro _ ⟨r,rfl⟩
  change Subsingleton (CategoryTheory.Sheaf.H
    ((TopCatRestrict.TopCat.Sheaf.restrict AddCommGrpCat (NewtonPrincipalOpen r).isOpenEmbedding).obj
      (coefficientSheaf k)) 2)
  rw [restrictedCoefficientSheaf_eq]
  exact AddCommGrpCat.isZero_iff_subsingleton.mp (witnessZeroPole_principalNewton_H2_zero k r)

#print axioms witnessZeroPole_higherDirectImage_one_zero
#print axioms witnessZeroPole_higherDirectImage_two_zero

end
end MumfordUpstream.CubicToricHigherDirectImage
