import MumfordUpstream.CubicWitnessRegularAnalyticResidueCochains
import MumfordUpstream.CubicWitnessRegularAnalyticLog
import MumfordUpstream.PositiveSignedResidueComponentReadout

/-! Read the degree-four and degree-five analytic residue coefficients
on the actual regular witness pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicAmbient AlgebraicExteriorModuleSheaf
open MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev j := witnessOriginalComplementInRegular
private abbrev i := witnessRegularDivisorInclusion
private abbrev W := schemeComplexPointsFunctor.obj Y
private abbrev I := i.left.ker
private abbrev J := I.subschemeι
private abbrev hJ := witnessOriginalRegularLogBoundary_invertible
private abbrev hDisjoint := witnessOriginalRegularLog_disjoint

local instance residueComponentAmbientNonempty : Nonempty Y.left :=
  Nonempty.map i.left (inferInstance : Nonempty D.left)
local instance residueComponentCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance residueComponentAmbientIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev M (q : ℕ) := analyticCartierLogOrdinaryTermMap j J hJ hDisjoint q
local instance residueComponentOrdinary_mono (q : ℕ) : Mono (M q) :=
  witnessRegularAnalyticLogOrdinary_mono q

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev O := analyticOrdinaryHolomorphicCochains Y
private abbrev L := witnessRegularAnalyticLogCochains hd
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, a.f (q+1) ≫ r q = 0)

private abbrev v :=
  (SignedResidueCochainSequence.sequence O L K a r hr₀ hr har).g

set_option linter.defProp false in
def witnessRegularAnalyticResidueComponent_read (q : ℕ) :=
  SignedResidueCochainSequence.positiveSignedResidue_comp_read (v r hr₀ hr har) q

#print axioms witnessRegularAnalyticResidueComponent_read

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
