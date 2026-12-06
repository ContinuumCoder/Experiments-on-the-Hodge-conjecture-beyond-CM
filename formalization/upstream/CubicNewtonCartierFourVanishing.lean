import MumfordUpstream.CubicNewtonCartierTopVanishing
import MumfordUpstream.CubicNewtonFourCoefficientCech

/-! The actual degree-four Cartier log sheaf has vanishing second
cohomology, by the five native coefficient Čech calculations. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev X := witnessNewtonScheme
private abbrev U := witnessNewtonMaximalOpens
private abbrev A := (SheafOfModules.toSheaf X.ringCatSheaf).obj (newtonExceptionalLogForms 4)
private abbrev G := A.obj

local instance newtonCartierFourVanishingComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

private def newtonFourCoefficientCartierEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceFourCoefficientSections S ≃+ (newtonExceptionalLogForms 4).val.obj (op (openFace S)) := by
  let f := newtonFourCoefficientCartierLinear S a ha
  have h : Function.Bijective f :=
    (newtonExceptionalLogSection_bijective 4 S a ha).comp (newtonFourNumeratorOnFaceEquiv S a ha).bijective
  exact (LinearEquiv.ofBijective f h).toAddEquiv

/-- The second cohomology of the actual logarithmic four-form sheaf
on the Newton modification vanishes. -/
theorem newtonCartierFour_H2_zero :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology X) 2).obj A) := by
  let F := fourCoefficientPresheaf
  let j (S : NewtonFace) := S.property.choose
  let hj (S : NewtonFace) : S ≤ maximalFace (j S) := S.property.choose_spec
  let e (S : NewtonFace) : F.obj (op (openFace S)) ≃+ G.obj (op (openFace S)) :=
    newtonFourCoefficientCartierEquiv S (j S) (hj S)
  have he {S T : NewtonFace} (h : S ≤ T) (x : F.obj (op (openFace T))) :
      e S (F.map (homOfLE (openFace_le h)).op x) =
        G.map (homOfLE (openFace_le h)).op (e T x) :=
    (newtonFourCoefficientCartierLinear_restrict h (j T) (j S) (hj T) (hj S) x).symm
  exact newtonCartierCechExactness_implies_cohomologyZero 4 1
    (newtonFaceCech_exact_of_equiv F G e he 1 fourCoefficientPresheaf_Cech_H2_exact)

#print axioms newtonCartierFour_H2_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
