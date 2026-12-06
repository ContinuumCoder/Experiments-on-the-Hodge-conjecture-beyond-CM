import MumfordUpstream.GaussianCompactTestKernelTransport
import MumfordUpstream.GaussianTestFibrePullback
import MumfordUpstream.GaussianOddFibreOpenCompatibility
import MumfordUpstream.GaussianOddSurfaceBasis
import MumfordUpstream.TransportedDualTests
import MumfordUpstream.FamilyBettiCupTransport
import MumfordUpstream.MiddlePairingCupKernel

/-! Transport of dual surface classes detects the actual odd quotient
at a parameter where all compact test families are smooth. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace Polynomial
open Mumford.Cubic Mumford.Betti Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.SimplyConnectedLocalSheaf Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.FamilyBettiPullback MumfordUpstream.LocalSystemTransportNaturality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev S (g : ℂ[X]) := (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g)
private abbrev O (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s
local instance gaussianParabolicTestDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]} (h : d ∣ g)

private abbrev X (u : ℂ[X]) := gaussianPrincipalTotalSpace Y u
private abbrev f (u : ℂ[X]) := gaussianPrincipalRestrictedMap Y u
private abbrev L (u : ℂ[X]) := flatFamilyR4 (f Y u)
private abbrev Q (u : ℂ[X]) := gaussianOddCoefficient Y u
private abbrev q (u : ℂ[X]) := gaussianCompactFourToOdd Y u
private abbrev R8 := (DerivedCategory.Plus.homologyFunctor (RationalSheaves (S d)) (8 : ℤ)).obj
  (directImageConstant (f Y d))
private abbrev baseInclusion := gaussianPrincipalParameterInclusionOfDvd h

variable [LocallyPathConnectedSpace (X Y d)] [StronglyLocallyContractibleSpace (X Y d)]
  [MetrizableSpace (X Y d)] [LocallyPathConnectedSpace (S d)]
  (J : InjectiveResolution (constantRationalSheaf (X Y d)))

private abbrev read (x : S d) := derivedStalkToFiberBetti (f Y d) J 4 x
private abbrev fibreCupZero (x : S d) (u v : directImageStalk (f Y d) 4 x) :=
  singularCohomologyCup (fiberSpace (f Y d) x) 4 4 (read Y J x u) (read Y J x v) = 0

variable (c₀ c₁ : ℂ)
  (hc₀ : schemeComplexPoints.underlying (finiteParameterPoint c₀) ∈ O d)
  (hc₁ : schemeComplexPoints.underlying (finiteParameterPoint c₁) ∈ O g)
  (F₀ : GaussianSmoothFibre Y c₀) (F₁ : GaussianSmoothFibre Y c₁)

private abbrev a := gaussianAnalyticFibreParameter d c₀ hc₀
private abbrev b := gaussianAnalyticFibreParameter g c₁ hc₁
private abbrev b' := gaussianAnalyticFibreParameter d c₁ (gaussianPrincipalParameterOpen_le_of_dvd h hc₁)
private abbrev α := gaussianTestFibreReadout Y d c₀ hc₀ F₀ J
private abbrev β := gaussianTestFibreReadout Y d c₁ (gaussianPrincipalParameterOpen_le_of_dvd h hc₁) F₁ J

/-- Kernel detection can be carried out at a smooth comparison point,
even when the individual Hilbert paths run through the larger open. -/
theorem gaussianOddQuotient_zero_of_compactDualTests
    (hg : g ≠ 0) (remove : FundamentalGroupSurjectionAfterFiniteRemoval)
    (hChart : ContractibleProductChartBasis (f Y d)) (hL : HasLocalGermBasis (L Y d))
    (hLg : HasLocalGermBasis (L Y g)) (hQ : HasLocalGermBasis (Q Y d))
    (Td : LocalSystemPathTransport (L Y d)) (Tg : LocalSystemPathTransport (L Y g))
    (Tq : LocalSystemPathTransport (Q Y d)) (T8 : LocalSystemPathTransport (R8 Y (d := d)))
    (hTd : IsLocalSectionTransport Td) (hTg : IsLocalSectionTransport Tg)
    (hTq : IsLocalSectionTransport Tq) (hT8 : IsLocalSectionTransport T8)
    {I : Type} (N : I → RationalSheaves (S g)) (r : ∀ i, L Y g ⟶ N i)
    (v : ∀ i, LocalSystemPathTransport (N i)) (hN : ∀ i, HasLocalGermBasis (N i))
    (hv : ∀ i, IsLocalSectionTransport (v i))
    {A : Type} (u : A → directImageStalk (f Y d) 4 (a c₀ hc₀))
    (paths : A → Path.Homotopic.Quotient (a c₀ hc₀) (b' h c₁ hc₁))
    (detect : ∀ x : F₀.F.rationalCohomology 4,
      (∀ i, pairing F₀.F 4 4 (by rw [F₀.dimension]) (α Y J c₀ hc₀ F₀ (u i)) x = 0) →
      gaussianActualFibreOddRestriction Y c₀ F₀ x = 0)
    (E : (ST (a c₀ hc₀)).obj (Q Y d) ≃ₗ[ℚ] gaussianActualFibreOddSpace Y c₀ F₀)
    (hE : ∀ x, E ((ST (a c₀ hc₀)).map (q Y d) x) =
      gaussianActualFibreOddRestriction Y c₀ F₀ (α Y J c₀ hc₀ F₀ x))
    (test : ∀ i x,
      (∀ j, (ST (b c₁ hc₁)).map (r j) ((gaussianCompactFourStalkIso Y h (b c₁ hc₁)).hom x) = 0) →
      pairing F₁.F 4 4 (by rw [F₁.dimension])
        (β Y h J c₁ hc₁ F₁ (Td.along (paths i) (u i))) (β Y h J c₁ hc₁ F₁ x) = 0)
    (x : directImageStalk (f Y g) 4 (b c₁ hc₁))
    (hx : ∀ i, (ST (b c₁ hc₁)).map (r i) x = 0) :
    (ST (b c₁ hc₁)).map (q Y g) x = 0 := by
  let _ : LocallyPathConnectedSpace (S g) := gaussianPrincipalParameter_locallyPathConnected g
  let _ : LocallyConnectedSpace (S d) := inferInstance
  let e := gaussianCompactFourStalkIso Y h (b c₁ hc₁)
  let eQ := gaussianOddCoefficientStalkIso Y h (b c₁ hc₁)
  let y := e.inv x
  let K (x : directImageStalk (f Y d) 4 (b' h c₁ hc₁)) :=
    ∀ j, (ST (b c₁ hc₁)).map (r j) (e.hom x) = 0
  have hy : K y := by intro i; change (ST (b c₁ hc₁)).map (r i) (e.hom (e.inv x)) = 0; rw [Iso.inv_hom_id_apply]; exact hx i
  have hLoop := gaussianCompactTestKernel_transport_loops Y h hg remove (b c₁ hc₁) hL hLg
    Td Tg hTd hTg N r hN v hv
  have hCup {s t : S d} (p : Path.Homotopic.Quotient s t) (x z : directImageStalk (f Y d) 4 s) :
      fibreCupZero Y J t (Td.along p x) (Td.along p z) ↔ fibreCupZero Y J s x z :=
    transport_preserves_fibreCup_zero (f Y d) J hChart 4 4 Td Td T8 hTd hTd hT8 p x z
  have hNatural {s t : S d} (p : Path.Homotopic.Quotient s t) (z : directImageStalk (f Y d) 4 s) :
      (ST t).map (q Y d) (Td.along p z) = Tq.along p ((ST s).map (q Y d) z) :=
    transport_natural_morphism (q Y d) hL hQ Td Tq hTd hTq p z
  have hDetect (x : directImageStalk (f Y d) 4 (a c₀ hc₀))
      (hx : ∀ i, fibreCupZero Y J (a c₀ hc₀) (u i) x) : (ST (a c₀ hc₀)).map (q Y d) x = 0 := by
    apply E.injective
    rw [hE, map_zero]
    apply detect
    intro i
    exact (middlePairing_pullback_eq_zero_iff_cup _ (TopCat.isoOfHomeo
      (gaussianSmoothFibreAnalyticComparison Y d c₀ hc₀ F₀)) 4 (by rw [F₀.dimension])
      (read Y J _ (u i)) (read Y J _ x)).mpr (hx i)
  have hTest (i : A) (x : directImageStalk (f Y d) 4 (b' h c₁ hc₁)) (hx : K x) :
      fibreCupZero Y J (b' h c₁ hc₁) (Td.along (paths i) (u i)) x := by
    exact (middlePairing_pullback_eq_zero_iff_cup _ (TopCat.isoOfHomeo
      (gaussianSmoothFibreAnalyticComparison Y d c₁ (gaussianPrincipalParameterOpen_le_of_dvd h hc₁) F₁))
      4 (by rw [F₁.dimension]) (read Y J _ (Td.along (paths i) (u i))) (read Y J _ x)).mp (test i x hx)
  have hd : d ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := h
    rw [hz,zero_mul] at hk
    exact hg hk
  have hJoined : Joined (a c₀ hc₀) (b' h c₁ hc₁) :=
    (gaussianPrincipalAnalyticParameter_pathConnected d hd).joined _ _
  let r₀ : Path.Homotopic.Quotient (a c₀ hc₀) (b' h c₁ hc₁) :=
    ⟦hJoined.somePath⟧
  have hZero := quotient_zero_of_independently_transported_dual_tests Td Tq (q Y d)
    (fibreCupZero Y J) hCup hNatural K hLoop u paths r₀ hDetect hTest y hy
  have hEq := ConcreteCategory.congr_hom (gaussianOddCoefficientStalkIso_factor Y h (b c₁ hc₁)) y
  change eQ.hom ((ST (b' h c₁ hc₁)).map (q Y d) y) =
    (ST (b c₁ hc₁)).map (q Y g) (e.hom (e.inv x)) at hEq
  rw [hZero, map_zero, Iso.inv_hom_id_apply] at hEq
  exact hEq.symm

#print axioms gaussianOddQuotient_zero_of_compactDualTests

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
