import MumfordUpstream.GaussianHilbertEndpointTransport
import MumfordUpstream.GaussianHilbertSheetFibreMap
import MumfordUpstream.GaussianHilbertAnchorClass

/-! Transport a chosen geometric surface class in the original
Gaussian fibre to the literal sheet of its completed multisection. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.CurveFiberStalk MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev A := Spec (.of ℂ[X])

theorem gaussianPrincipalFinitePoint_underlying_mem (d : ℂ[X]) (c : ℂ) (hc : d.eval c ≠ 0) :
    schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen d).opensRange := by
  have h : finiteParameterPoint c ∈ gaussianPrincipalAnalyticParameter d := by
    change finiteParameterPoint c ∈ Set.range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver d))
    rw [gaussianPrincipalParameterOpenOver_pointRange]
    exact ⟨c,hc,rfl⟩
  rw [gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen] at h
  exact h

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (d : ℂ[X]) {g : ℂ[X]}
  {P : Polynomial ℚ} (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P)
  (G : H.Components) (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G)))

private abbrev X := gaussianPrincipalTotalSpace Y d
private abbrev f := gaussianPrincipalRestrictedMap Y d
private abbrev V (g : ℂ[X]) : A.Opens := PrimeSpectrum.basicOpen g
private abbrev U (g : ℂ[X]) := hilbertMultisectionSource H G R (V g)
private abbrev ν (g : ℂ[X]) := hilbertMultisectionMap H G R (V g)
private abbrev k (g : ℂ[X]) := hilbertCoverBaseInclusion (V g)

theorem exists_gaussianHilbertAnchorTransport
    [LocallyPathConnectedSpace (X Y d)] [StronglyLocallyContractibleSpace (X Y d)] [MetrizableSpace (X Y d)]
    (J : InjectiveResolution (constantRationalSheaf (X Y d)))
    (τ : LocalSystemPathTransport (flatFamilyR4 (f Y d))) (hτ : IsLocalSectionTransport τ)
    (connected : IntegralComplexAnalyticOpenPathConnected)
    (flatTransport : ClassicalFlatHilbertSurfaceParallelTransport)
    (hSmooth : Smooth (Y.parameter.left ∣_ (gaussianPrincipalParameterOpen d).opensRange))
    (hdg : d ∣ g) (hg : g ≠ 0)
    (D : CompletedHilbertMultisection (ν Y H G R g) (k g) g)
    (c₀ c₁ : ℂ) (hc₀ : d.eval c₀ ≠ 0)
    (hc₁ : schemeComplexPoints.underlying (finiteParameterPoint c₁) ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (F₀ : GaussianSmoothFibre Y c₀) (F₁ : GaussianSmoothFibre Y c₁)
    (Z : DimensionCycleSupport F₀.F 2)
    (a : Over.mk (gaussianFiniteFamilyPoint c₀) ⟶ H.parameter)
    (ha : a.left (⊥ : PrimeSpectrum ℂ) ∈ G.val)
    (hClass : Hilbert.Functor.pullbackFamily _ a H.universal =
      hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint c₀) F₀.hilbertFibreIso F₀.hilbertFibreIso_over Z)
    (z : (D.cover hg).openCurve)
    (hz : (D.cover hg).ν z = gaussianAnalyticFibreParameter g c₁ hc₁) :
    let b₀ := gaussianPrincipalFinitePoint_underlying_mem d c₀ hc₀
    let b₁ := (gaussianPrincipalParameterOpen_le_of_dvd hdg) hc₁
    let s₀ := gaussianAnalyticFibreParameter d c₀ b₀
    let s₁ := gaussianAnalyticFibreParameter d c₁ b₁
    ∀ w : directImageStalk (f Y d) 4 s₀,
      flatHilbertFibreReadout (f Y d) J s₀ F₀.F (gaussianSmoothFibreAnalyticComparison Y d c₀ b₀ F₀) w =
        F₀.F.rationalCycleClass 2 (Finsupp.single Z 1) →
      ∃ (t : schemeComplexPoints (U Y H G R g)) (_ : schemeComplexPoints.map D.immersion t = z.val)
        (r : Path.Homotopic.Quotient s₀ s₁)
        (h : schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) = finiteParameterPoint c₁),
        flatHilbertFibreReadout (f Y d) J s₁ F₁.F (gaussianSmoothFibreAnalyticComparison Y d c₁ b₁ F₁)
          (τ.along r w) =
          hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint c₁) F₁.hilbertFibreIso F₁.dimension
            (Hilbert.Functor.pullbackFamily _ (gaussianHilbertSheetFibreMap H G R g D c₁ t h) H.universal) := by
  intro b₀ b₁ s₀ s₁ w hw
  have hZ : schemeComplexPoints.map D.parameter z.val ∈ gaussianPrincipalAnalyticParameter g := z.property
  have hZ' : schemeComplexPoints.map D.parameter z.val = finiteParameterPoint c₁ := congrArg Subtype.val hz
  obtain ⟨t,ht,x,y,hx,hy,⟨η⟩⟩ :=
    exists_gaussianHilbertMultisectionPath H c₀ connected hdg hc₀ G R D a ha z.val hZ
  have h := (congrArg (schemeComplexPoints.map D.parameter) ht).trans hZ'
  let e := gaussianHilbertSheetFibreMap H G R g D c₁ t h
  let c : Bool → ℂ := fun i => if i then c₁ else c₀
  let b (i : Bool) : schemeComplexPoints.underlying (finiteParameterPoint (c i)) ∈
      (gaussianPrincipalParameterOpen d).opensRange := by
    cases i
    · exact b₀
    · exact b₁
  let F (i : Bool) : GaussianSmoothFibre Y (c i) := by
    cases i
    · exact F₀
    · exact F₁
  let ι (i : Bool) : Over.mk (gaussianFiniteFamilyPoint (c i)) ⟶ H.parameter := by
    cases i
    · exact a
    · exact e
  have hι (i : Bool) : (ι i).left = (if i then y else x).val.left := by
    cases i
    · exact congrArg Over.Hom.left hx.symm
    · exact congrArg Over.Hom.left hy.symm
  have hA := gaussianHilbertAnchorClass F₀ Z H a hClass
  obtain ⟨r,hr⟩ := exists_gaussianHilbertEndpointTransport Y d H J τ flatTransport hSmooth hτ
    x y (Path.Homotopic.Quotient.mk η) c b F ι hι ⟨Z,hClass⟩ w (hw.trans hA.symm)
  exact ⟨t,ht,r,h,hr⟩

#print axioms gaussianPrincipalFinitePoint_underlying_mem
#print axioms exists_gaussianHilbertAnchorTransport

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
