import MumfordUpstream.CubicWitnessRegularResidueTriangle
import MumfordUpstream.CubicWitnessResidueLocallyConstantReadout
import MumfordUpstream.ClosedResidueCochainScalar
import MumfordUpstream.ClosedHolomorphicResidueConstantScalar
import MumfordUpstream.PositiveResidueSecondArrowScalar

/-! Complex scalar multiplication on the second and the third term of
the regular residue triangle, using the normalized closed Betti readout. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.ClosedZariskiHypercohomology MumfordUpstream.SignedResidueCochainSequence
open MumfordUpstream.PositiveCochainDerivedDirectImage MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.ComplexCochainScalar
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4300000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev V := schemeComplexPointsFunctor.obj D
private abbrev W := schemeComplexPointsFunctor.obj Y
private abbrev E := RegularSmoothness.NativeModel D
private abbrev i := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev c := witnessRegularDivisorInclusion.left.ker.subschemeι
private abbrev j := witnessOriginalComplementInRegular
private abbrev hI := witnessRegularCartier_isInvertible
private abbrev hJ := witnessRegularCartier_disjoint
private abbrev hi : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion
private abbrev P := TopCat.Sheaf.pushforward Ab i
private abbrev F := complexSheafUnderlying V
local instance residueTriangleScalarCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance residueTriangleScalarNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty D.left)
local instance residueTriangleScalarIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance residueTriangleScalarMono : ∀ q, Mono (analyticCartierLogOrdinaryTermMap j c hI hJ q) :=
  witnessRegularAnalyticLogOrdinary_mono
local instance residueTriangleScalarDerived : HasDerivedCategory (W.Sheaf Ab) := HasDerivedCategory.standard _
local instance residueTriangleScalarChart : ChartedSpace E V :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints D))
local instance residueTriangleScalarManifold : IsManifold 𝓘(ℂ,E) ∞ V :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints D))
local instance residueTriangleScalarPushAdd : P.Additive := ⟨by intros; rfl⟩
local instance residueTriangleScalarForgetAdd : F.Additive := complexSheafUnderlying_additive V

private abbrev Q := DerivedCategory.Plus.Q (C := W.Sheaf Ab)
private abbrev S := DerivedCategory.Plus.singleFunctor (W.Sheaf Ab) 1
private abbrev K := witnessRegularAnalyticClosedCochains
private abbrev L := witnessRegularAnalyticLogCochain
private abbrev L₀ := positiveComplex (analyticOrdinaryHolomorphicCochains D)
private abbrev L₁ := additiveHolomorphicPlus V E
private abbrev hd := witnessRegularAnalyticLogDifferential
private abbrev a := witnessRegularAnalyticOrdinaryLogInclusion hd
private abbrev Pc := P.mapCochainComplexPlus
private abbrev sh := shiftFunctor (CochainComplex.Plus (V.Sheaf Ab)) (-1 : ℤ)
private abbrev e := closedAnalyticResidueDescentIso i witnessRegularClosedHolomorphicPlusIso
private abbrev m := holomorphicUnderlyingPositiveIso V E
private abbrev b := e ≪≫ Pc.mapIso (sh.mapIso m)

/-- Multiplication by a complex scalar on the genuine shifted analytic residue. -/
def witnessRegularClosedResidueDerivedScalar (s : ℂ) :
    Q.obj ((positiveComplex K)⟦(-1 : ℤ)⟧) ⟶ Q.obj ((positiveComplex K)⟦(-1 : ℤ)⟧) :=
  Q.map ((positiveComplexMap (witnessRegularAnalyticClosedScalar s))⟦(-1 : ℤ)⟧')

theorem witnessRegularSignedClosedResidueIso_scalar (s : ℂ) :
    witnessRegularClosedResidueDerivedScalar s ≫ witnessRegularSignedClosedResidueIso.hom =
      witnessRegularSignedClosedResidueIso.hom ≫
        S.map (P.map (locallyConstantComplexScalar V s)) := by
  let w := positiveComplexMap (witnessRegularAnalyticClosedScalar s)
  let u := (F.mapCochainComplexPlus).map (witnessClosedHolomorphicLinearScalar s)
  let v := positiveComplexMap (analyticOrdinaryHolomorphicScalar D s)
  let t := (closedShiftedHolomorphicToLocallyConstant D i hi).hom
  have he : w⟦(-1 : ℤ)⟧' ≫ e.hom = e.hom ≫ Pc.map (sh.map u) :=
    closedAnalyticResidueDescentIso_comm i witnessRegularClosedHolomorphicPlusIso w u
      (witnessRegularClosedHolomorphicPlusIso_scalar s)
  have hu : u ≫ m.hom = m.hom ≫ v := witnessRegularHolomorphicUnderlyingPositiveIso_scalar s
  have hb : w⟦(-1 : ℤ)⟧' ≫ b.hom = b.hom ≫ Pc.map (sh.map v) := by
    change w⟦(-1 : ℤ)⟧' ≫ (e.hom ≫ Pc.map (sh.map m.hom)) =
      (e.hom ≫ Pc.map (sh.map m.hom)) ≫ Pc.map (sh.map v)
    rw [← Category.assoc, he, Category.assoc, ← Pc.map_comp, ← sh.map_comp, hu,
      sh.map_comp, Pc.map_comp, Category.assoc]
  have ht : Q.map (Pc.map (sh.map v)) ≫ t = t ≫ S.map (P.map (locallyConstantComplexScalar V s)) :=
    closedShiftedHolomorphicToLocallyConstant_scalar D i hi s
  change Q.map (w⟦(-1 : ℤ)⟧') ≫ (Q.map b.hom ≫ t) =
    (Q.map b.hom ≫ t) ≫ S.map (P.map (locallyConstantComplexScalar V s))
  rw [← Q.map_comp_assoc,hb,Q.map_comp_assoc,ht,Category.assoc]

variable (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))
  (har : ∀ q, a.f (q+1) ≫ r q = 0)
  (hRows : ∀ q, (ShortComplex.mk (a.f (q+1)) (r q) (har q)).ShortExact)

theorem witnessRegularAnalyticResidueTriangle_scalar_second (s : ℂ)
    (hs : ∀ q, analyticCartierLogScalarTerm c hI (q+1) s ≫ r q =
      r q ≫ (witnessRegularAnalyticClosedScalar s).f q) :
    witnessRegularAnalyticLogDerivedScalar s ≫ (witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows).mor₂ =
      (witnessRegularAnalyticResidueTriangle r hr₀ hr har hRows).mor₂ ≫ witnessRegularClosedResidueDerivedScalar s := by
  let u := analyticCartierLogScalar j c hI hJ hd s
  let v := witnessRegularAnalyticClosedScalar s
  let k := positiveComplexMap (residueMap L K r hr₀ hr) ≫ (positiveShiftedResidueIso K).inv
  have hk : positiveComplexMap u ≫ k = k ≫ (positiveComplexMap v)⟦(-1 : ℤ)⟧' :=
    positiveResidueSecondArrow_comm L K r hr₀ hr u v hs
  change Q.map (positiveComplexMap u) ≫ Q.map k = Q.map k ≫ Q.map ((positiveComplexMap v)⟦(-1 : ℤ)⟧')
  rw [← Q.map_comp, ← Q.map_comp, hk]

#print axioms witnessRegularSignedClosedResidueIso_scalar
#print axioms witnessRegularAnalyticResidueTriangle_scalar_second

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
