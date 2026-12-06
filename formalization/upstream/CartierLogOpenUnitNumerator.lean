import MumfordUpstream.CartierLogOpenAffineSections
import MumfordUpstream.CartierLogAffineGeneratorChange

/-! On a common affine open, the comparison of actual logarithmic
modules sends a numerator to the same fraction with the new equation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf.CartierLogOpenAffineChart

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

attribute [local instance] sectionAlgebra

private abbrev Inv {X E : Scheme.{0}} (c : E ⟶ X) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c)

variable {X Y : Over complexBase} {C : Y.left.IdealSheafData} {D : X.left.IdealSheafData}
  {f : X ⟶ Y} [IsOpenImmersion f.left]
  (U : CartierLogOpenAffineChart (C := C) (D := D) f)
  (hC : Inv C.subschemeι) (hD : Inv D.subschemeι) (q : ℕ)

private abbrev R := Γ(X.left,U.key.1)
private abbrev e := logOpenImageAlgEquiv f U.key.1

theorem restrictSections_changedGenerator
    (s : R U) (u : (R U)ˣ)
    (hU : conormalIdeal X D.subschemeι (op U.key.1) = Ideal.span {s})
    (hs : IsRegular s) (he : e U U.eqn = (u : R U)*s)
    (w : logNumeratorLattice (K := ℂ) q U.eqn)
    (v : logNumeratorLattice (K := ℂ) q s)
    (hv : exteriorFormsEquivOfAlgEquiv (e U) q w.val = (u : R U) • v.val) :
    U.restrictSections hC hD q (U.sourceNumerator hC q w) =
      cartierLogAffineSectionFromNumerator X D.subschemeι q U.key s hU hs hD v := by
  rw [restrictSections_numerator]
  exact cartierLogAffineSectionFromNumerator_changeGenerator X D.subschemeι q U.key
    _ s u U.targetIdeal U.targetRegular hU hs hD he (logNumeratorEquivOfAlgEquiv (e U) q U.eqn w) v hv

#print axioms restrictSections_changedGenerator

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf.CartierLogOpenAffineChart
