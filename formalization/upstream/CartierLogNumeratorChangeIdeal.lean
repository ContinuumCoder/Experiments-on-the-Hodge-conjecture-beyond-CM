import MumfordUpstream.CartierLogDifferentialSheaf
import MumfordUpstream.CartierLogOpenTargetIdeal

/-! Replacing a Cartier ideal by an equal ideal preserves its literal
numerator sections. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

attribute [local instance] sectionAlgebra

variable (Y : Over complexBase) {I J : Y.left.IdealSheafData} (h : I = J)
  (V : Y.left.affineOpens) (q : ℕ)
  (t : Γ(Y.left,V.1)) (ht : IsRegular t)

private abbrev Inv (I : Y.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)

theorem cartierLogAffineSectionFromNumerator_changeIdeal
    (hI : Inv Y I) (hJ : Inv Y J)
    (hIt : conormalIdeal Y I.subschemeι (op V.1) = Ideal.span {t})
    (hJt : conormalIdeal Y J.subschemeι (op V.1) = Ideal.span {t})
    (w : logNumeratorLattice (K := ℂ) q t) :
    (cartierLogTargetIdealIso hI hJ h q).hom.val.app (op V.1)
        (cartierLogAffineSectionFromNumeratorLinear Y I.subschemeι q V t hIt ht hI w) =
      cartierLogAffineSectionFromNumeratorLinear Y J.subschemeι q V t hJt ht hJ w := by
  subst J
  rfl

theorem cartierLogAffineSectionFromNumerator_changeEquation
    (hI : Inv Y I) {s : Γ(Y.left,V.1)} (hEq : t = s) (hs : IsRegular s)
    (hIt : conormalIdeal Y I.subschemeι (op V.1) = Ideal.span {t})
    (hIs : conormalIdeal Y I.subschemeι (op V.1) = Ideal.span {s})
    (w : logNumeratorLattice (K := ℂ) q t) :
    cartierLogAffineSectionFromNumeratorLinear Y I.subschemeι q V t hIt ht hI w =
      cartierLogAffineSectionFromNumeratorLinear Y I.subschemeι q V s hIs hs hI
        (cast (congrArg (fun z => ↥(logNumeratorLattice (K := ℂ) q z)) hEq) w) := by
  subst s
  rfl

#print axioms cartierLogAffineSectionFromNumerator_changeIdeal
#print axioms cartierLogAffineSectionFromNumerator_changeEquation

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
