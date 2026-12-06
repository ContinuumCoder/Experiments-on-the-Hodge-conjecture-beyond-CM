import MumfordUpstream.CubicWitnessRegularClosedAnalyticPushforward
import MumfordUpstream.CubicWitnessRegularLocalizationFirstSquare
import MumfordUpstream.ClosedHolomorphicResidueConstant
import MumfordUpstream.BoundedBelowShortExactTriangle
import MumfordUpstream.DerivedTriangleResidueEpi

/-! The analytic residue sequence on the original cubic pair determines
its actual distinguished triangle and its closed coefficient line. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open CubicAlgebraicAmbient MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev W := schemeComplexPointsFunctor.obj Y
private abbrev Z := schemeComplexPointsFunctor.obj D
private abbrev j := witnessOriginalComplementInRegular
private abbrev i : Z ⟶ W := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev c := witnessRegularDivisorInclusion.left.ker.subschemeι
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint
private abbrev A := W.Sheaf Ab
private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev C := (sheafForget Z).obj (locallyConstantSheaf Z)

local instance residueTriangleAmbientNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D.left)
local instance residueTriangleAmbientCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance residueTriangleAmbientIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance residueTriangleMono : ∀ q, Mono (analyticCartierLogOrdinaryTermMap j c hI hJ q) :=
  witnessRegularAnalyticLogOrdinary_mono
local instance residueTriangleDerived : HasDerivedCategory A := HasDerivedCategory.standard _
private abbrev Q := DerivedCategory.Plus.Q (C := A)

private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev L := witnessRegularAnalyticLogCochain
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, a.f (q+1) ≫ r q = 0)
  (hRows : ∀ q, (ShortComplex.mk (a.f (q+1)) (r q) (har q)).ShortExact)

private abbrev S := witnessRegularAnalyticResidueSequence hd r hr₀ hr har
private abbrev hS := witnessRegularAnalyticResidueSequence_shortExact hd r hr₀ hr har hRows

def witnessRegularAnalyticResidueTriangle : Triangle (DerivedCategory.Plus A) :=
  BoundedBelowShortExactTriangle.triangle (S r hr₀ hr har) (hS r hr₀ hr har hRows)

theorem witnessRegularAnalyticResidueTriangle_distinguished :
    witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows ∈ distTriang _ :=
  BoundedBelowShortExactTriangle.triangle_distinguished (S r hr₀ hr har) (hS r hr₀ hr har hRows)

theorem witnessRegularAnalyticResidueTriangle_firstSquare :
    (witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows).mor₁ ≫ witnessRegularLogLocalizationMap =
    witnessRegularHolomorphicConstantIso.hom ≫ witnessRegularLocalizationTriangle.mor₁ :=
  witnessRegularLogLocalization_firstSquare

def witnessRegularAnalyticResidueTriangle_closedIso :
    (witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows).obj₃ ≅
      (DerivedCategory.Plus.singleFunctor A 1).obj (P.obj C) := by
  let hi := schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion
  let sh := shiftFunctor (CochainComplex.Plus A) (-1 : ℤ)
  let L₀ := analyticOrdinaryHolomorphicCochains D
  let e : positiveComplex K ≅ P.mapCochainComplexPlus.obj (positiveComplex L₀) :=
    (CochainComplex.Plus.fullyFaithfulι A).preimageIso
      (Complex.Extension.mapExtendIso P (ComplexShape.embeddingUpIntGE 0) L₀).symm
  exact Q.mapIso (sh.mapIso e) ≪≫ closedHolomorphicResidueToLocallyConstant D i hi

theorem witnessRegularAnalyticResidueTriangle_firstIsLE :
    (witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows).obj₁.IsLE 0 :=
  (DerivedCategory.Plus.TStructure.t (C := A)).isLE_of_iso (holomorphicOrdinaryToLocallyConstant Y).symm 0

theorem witnessRegularAnalyticResidueTriangle_thirdIsLE :
    (witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows).obj₃.IsLE 1 :=
  (DerivedCategory.Plus.TStructure.t (C := A)).isLE_of_iso
    (witnessRegularAnalyticResidueTriangle_closedIso r hr₀ hr har hRows).symm 1

#print axioms witnessRegularAnalyticResidueTriangle_distinguished
#print axioms witnessRegularAnalyticResidueTriangle_firstSquare
#print axioms witnessRegularAnalyticResidueTriangle_closedIso
#print axioms witnessRegularAnalyticResidueTriangle_thirdIsLE

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
