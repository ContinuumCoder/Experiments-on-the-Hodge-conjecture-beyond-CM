import MumfordUpstream.SmoothIntegralFamily
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Smooth.StandardSmooth

/-! Complex scalar fibres determine integrality of a smooth family. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X B : Scheme.{0}} (s : B ⟶ Spec (.of ℂ)) (f : X ⟶ B)

/-- A geometric fibre at a complex closed point is canonically the
fibre over its complex character. -/
def fibreIsoClosedComplexPoint [LocallyOfFiniteType s] (x : B) (hx : IsClosed ({x} : Set B)) :
    pullback f (pointOfClosedPoint s x hx) ≅ f.fiber x := by
  let g := B.fromSpecResidueField x
  let r := Spec.map (residueFieldIsoBase s x hx).hom
  let p := f.fiberToSpecResidueField x
  let u := pullback.fst p r
  let : IsIso r := inferInstanceAs (IsIso (Spec.map (residueFieldIsoBase s x hx).hom))
  let : IsIso u := inferInstanceAs (IsIso (pullback.fst p r))
  let E := ((IsPullback.of_hasPullback p r).paste_horiz (IsPullback.of_hasPullback f g)).isoPullback
  exact E.symm ≪≫ asIso u

/-- If every complex scalar fibre is integral, then a smooth family
over an irreducible smooth Jacobson complex base is integral. -/
theorem smoothComplexFamily_isIntegral_of_scalarFibres
    [IrreducibleSpace B] [JacobsonSpace B] [Smooth f] [Smooth s]
    (hFibres : ∀ p : Spec (.of ℂ) ⟶ B, p ≫ s = 𝟙 _ → IsIntegral (pullback f p)) :
    IsIntegral X := by
  refine smoothComplexFamily_isIntegral_of_closedFibres (s := s) f ?_
  intro x hx
  have hx' : IsClosed ({x} : Set B) := hx
  let p := pointOfClosedPoint s x hx'
  let : IsIntegral (pullback f p) := hFibres p (pointOfClosedPoint_comp s x hx')
  let E := fibreIsoClosedComplexPoint s f x hx'
  exact E.hom.homeomorph.irreducibleSpace_iff.mp inferInstance

#print axioms fibreIsoClosedComplexPoint
#print axioms smoothComplexFamily_isIntegral_of_scalarFibres

/-- A principal complex line open is a smooth irreducible Jacobson base. -/
theorem principalLine_smooth (d : Polynomial ℂ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away d)))) := by
  let : Algebra.Smooth ℂ (Polynomial ℂ) := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℂ Unit)
  let : Algebra.Smooth (Polynomial ℂ) (Localization.Away d) := Algebra.Smooth.of_isLocalization_Away d
  let : Algebra.Smooth ℂ (Localization.Away d) := Algebra.Smooth.comp ℂ (Polynomial ℂ) (Localization.Away d)
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)

theorem smoothPrincipalLineFamily_isIntegral_of_scalarFibres (d : Polynomial ℂ) (hd : d ≠ 0)
    (g : X ⟶ Spec (.of (Localization.Away d))) [Smooth g]
    (hF : ∀ p : Spec (.of ℂ) ⟶ Spec (.of (Localization.Away d)),
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away d))) = 𝟙 _ →
      IsIntegral (pullback g p)) : IsIntegral X := by
  let : IsDomain (Localization.Away d) := Localization.Away.isDomain hd
  let S := Spec (.of (Localization.Away d))
  let b : S ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away d)))
  let : Smooth b := principalLine_smooth d
  let : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace b
  let : IrreducibleSpace S := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Localization.Away d)))
  exact smoothComplexFamily_isIntegral_of_scalarFibres b g hF

#print axioms smoothPrincipalLineFamily_isIntegral_of_scalarFibres

end
end MumfordUpstream
