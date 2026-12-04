import Mumford.CubicNewtonStrictEquationOverlap
import Mumford.CubicToricFaceSections
import OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv

/-! The exceptional monomials and their transition units in the
actual structure sheaf of the Newton modification. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The equation specified by a maximal chart, viewed in the literal
ring of sections of a Newton face open. -/
def newtonExceptionalSection (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Γ(witnessNewtonScheme, openFace S) :=
  (faceSectionRingIso S).inv (faceHeightMonomial a exceptionalBoundaryHeight S ha)

/-- The actual unit relating the two choices of affine equation. -/
def newtonExceptionalSectionUnit (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    Γ(witnessNewtonScheme, openFace S)ˣ :=
  Units.map (faceSectionRingIso S).inv.hom.toMonoidHom
    (faceHeightTransition S a b ha hb exceptionalBoundaryHeight)

theorem newtonExceptionalSection_restrict {S T : NewtonFace}
    (h : S ≤ T) (a : Fin 29) (ha : T ≤ maximalFace a) :
    witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op (newtonExceptionalSection T a ha) =
      newtonExceptionalSection S a (h.trans ha) := by
  let e := (faceSectionRingIso S).commRingCatIsoToRingEquiv
  let d := (faceSectionRingIso T).commRingCatIsoToRingEquiv
  apply e.injective
  have he := ConcreteCategory.congr_hom (faceSectionRingIso_restrict h) (newtonExceptionalSection T a ha)
  change e (witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op
    (d.symm (faceHeightMonomial a exceptionalBoundaryHeight T ha))) =
    rayRingRestriction h (d (d.symm (faceHeightMonomial a exceptionalBoundaryHeight T ha))) at he
  change e (witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op
    (d.symm (faceHeightMonomial a exceptionalBoundaryHeight T ha))) =
    e (e.symm (faceHeightMonomial a exceptionalBoundaryHeight S (h.trans ha)))
  rw [he, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rw [faceHeightMonomial, faceHeightMonomial, rayRingRestriction, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  rfl

theorem newtonExceptionalSection_transition (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    newtonExceptionalSection S a ha =
      (newtonExceptionalSectionUnit S a b ha hb).val * newtonExceptionalSection S b hb := by
  let e := (faceSectionRingIso S).commRingCatIsoToRingEquiv
  change e.symm (faceHeightMonomial a exceptionalBoundaryHeight S ha) =
    e.symm (faceHeightTransition S a b ha hb exceptionalBoundaryHeight).val *
      e.symm (faceHeightMonomial b exceptionalBoundaryHeight S hb)
  rw [← map_mul]
  apply congrArg e.symm
  exact (faceHeightTransition_mul S a b ha hb exceptionalBoundaryHeight).symm.trans (mul_comm _ _)

theorem newtonExceptionalSection_isRegular (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) : IsRegular (newtonExceptionalSection S a ha) := by
  let p := faceHeightMonomial a exceptionalBoundaryHeight S ha
  let u := chartHeightCharacter a exceptionalBoundaryHeight
  have he : rayRingToLaurent S p = AddMonoidAlgebra.single u 1 := by
    simp only [p, u, faceHeightMonomial, rayRingToLaurent,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      canonicalCharacterInclusion, faceHeightExponent]
    rfl
  have hu : IsUnit (rayRingToLaurent S p) := by
    rw [he]
    refine ⟨⟨AddMonoidAlgebra.single u 1, AddMonoidAlgebra.single (-u) 1, ?_, ?_⟩, rfl⟩
    · simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
    · simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  have hp : IsRegular p := by
    constructor
    · intro x y hx
      exact rayRingToLaurent_injective S
        (hu.isRegular.left (by simpa only [map_mul] using congrArg (rayRingToLaurent S) hx))
    · intro x y hx
      exact rayRingToLaurent_injective S
        (hu.isRegular.right (by simpa only [map_mul] using congrArg (rayRingToLaurent S) hx))
  exact RegularRingEquiv.BundleCycles.regular_ringEquiv
    (faceSectionRingIso S).commRingCatIsoToRingEquiv.symm p hp

#print axioms newtonExceptionalSection_restrict
#print axioms newtonExceptionalSection_transition
#print axioms newtonExceptionalSection_isRegular

end
end Mumford.Cubic.Toric
