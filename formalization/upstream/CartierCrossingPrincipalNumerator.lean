import MumfordUpstream.CartierCrossingPrincipalChart
import MumfordUpstream.CartierLogNumeratorChangeIdeal

/-! On a chart with unit auxiliary equation, the two Cartier
presentations use the same log numerator as an algebraic section. -/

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
set_option maxHeartbeats 2500000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] sectionAlgebra

variable {Y : Over complexBase} [Smooth Y.hom] {D : Scheme.{0}}
  {i : D ⟶ Y.left} [IsClosedImmersion i] (U : CartierCrossingSectionChart Y i ⊤)
  (ht : U.c.t = 1) (q : ℕ)

private abbrev Inv (I : Y.left.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι)
private theorem idealEq : i.ker * ⊤ = i.ker := Scheme.IdealSheafData.mul_top i.ker
include ht in
private theorem equationEq : U.c.g * U.c.t = U.c.g := by rw [ht,mul_one]

/-- View the same numerator as a log numerator for the crossing chart. -/
def CartierCrossingSectionChart.principalNumeratorToUnitCrossing
    (w : logNumeratorLattice (K := ℂ) q U.c.g) : logNumeratorLattice (K := ℂ) q (U.c.g * U.c.t) :=
  cast (congrArg (fun z => ↥(logNumeratorLattice (K := ℂ) q z)) (equationEq U ht).symm) w

theorem CartierCrossingSectionChart.principalNumeratorToUnitCrossing_val
    (w : logNumeratorLattice (K := ℂ) q U.c.g) :
    (U.principalNumeratorToUnitCrossing ht q w).val = w.val := by
  have h {g t : Γ(Y.left,U.U.1)} (e : g = t) (v : logNumeratorLattice (K := ℂ) q g) :
      (cast (congrArg (fun z => ↥(logNumeratorLattice (K := ℂ) q z)) e) v).val = v.val := by
    subst t
    rfl
  exact h (equationEq U ht).symm w

theorem CartierCrossingSectionChart.principalNumerator_section
    (hI : Inv i.ker) (hT : Inv (i.ker * ⊤))
    (w : logNumeratorLattice (K := ℂ) q U.c.g) :
    (cartierLogTargetIdealIso hI hT (idealEq (i := i)).symm q).hom.val.app (op U.U.1)
        (U.principalChart.sections hI q w) =
      U.additional.total.sections hT q (U.principalNumeratorToUnitCrossing ht q w) := by
  let C := U.principalChart
  let B := U.additional.total
  have h₁ := cartierLogAffineSectionFromNumerator_changeIdeal Y (idealEq (i := i)).symm U.U q
    U.c.g U.c.normalRegular hI hT C.conormal_principal
    (B.conormal_principal.trans (congrArg (fun z => Ideal.span {z}) (equationEq U ht))) w
  have h₂ := cartierLogAffineSectionFromNumerator_changeEquation Y (I := i.ker * ⊤) U.U q U.c.g
    U.c.normalRegular hT (equationEq U ht).symm B.regular
    (B.conormal_principal.trans (congrArg (fun z => Ideal.span {z}) (equationEq U ht)))
    B.conormal_principal w
  exact h₁.trans h₂

#print axioms CartierCrossingSectionChart.principalNumeratorToUnitCrossing_val
#print axioms CartierCrossingSectionChart.principalNumerator_section

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
