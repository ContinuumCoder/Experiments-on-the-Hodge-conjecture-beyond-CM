import MumfordUpstream.CubicNewtonCartierSectionBijective
import MumfordUpstream.CubicNewtonCartierCoefficientMaps
import MumfordUpstream.CubicToricCechFaceEquivalence
import MumfordUpstream.CubicNewtonCartierCechCohomology
import Mumford.CubicToricZeroPoleH1

/-! The degree-five Cartier logarithmic term has vanishing first
cohomology by the checked Newton coefficient calculation. -/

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
private abbrev A (q : ℕ) := (SheafOfModules.toSheaf X.ringCatSheaf).obj (newtonExceptionalLogForms q)
private abbrev G (q : ℕ) := (A q).obj

local instance newtonCartierTopVanishingComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

private def newtonTopCoefficientCartierEquiv (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    faceTopCoefficientSections S ≃+ (newtonExceptionalLogForms 5).val.obj (op (openFace S)) := by
  let f := newtonTopCoefficientCartierLinear S a ha
  have h : Function.Bijective f :=
    (newtonExceptionalLogSection_bijective 5 S a ha).comp (newtonTopNumeratorOnFaceEquiv S a ha).bijective
  exact (LinearEquiv.ofBijective f h).toAddEquiv

/-- The first cohomology of the actual log-volume sheaf on the
Newton modification vanishes. -/
theorem newtonCartierTop_H1_zero :
    IsZero ((Sheaf.functorH (Opens.grothendieckTopology X) 1).obj (A 5)) := by
  let F := zeroPolePresheaf 5
  let j (S : NewtonFace) := S.property.choose
  let hj (S : NewtonFace) : S ≤ maximalFace (j S) := S.property.choose_spec
  let e (S : NewtonFace) : F.obj (op (openFace S)) ≃+ (G 5).obj (op (openFace S)) :=
    newtonTopCoefficientCartierEquiv S (j S) (hj S)
  have he {S T : NewtonFace} (h : S ≤ T) (x : F.obj (op (openFace T))) :
      e S (F.map (homOfLE (openFace_le h)).op x) =
        (G 5).map (homOfLE (openFace_le h)).op (e T x) :=
    (newtonTopCoefficientCartierLinear_restrict h (j T) (j S) (hj T) (hj S) x).symm
  exact newtonCartierCechExactness_implies_cohomologyZero 5 0
    (newtonFaceCech_exact_of_equiv F (G 5) e he 0 (zeroPole_nativeCech_H1_exact 5))

#print axioms newtonCartierTop_H1_zero

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
