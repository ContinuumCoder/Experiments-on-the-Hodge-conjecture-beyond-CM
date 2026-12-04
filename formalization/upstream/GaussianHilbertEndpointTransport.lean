import MumfordUpstream.GaussianAffineFibreComparison
import MumfordUpstream.GaussianHilbertSurfaceTransport

/-! Transport between actual Gaussian smooth fibres along a Hilbert
path, with the ordinary cycle-class readouts at both endpoints. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev A := gaussianAffineParameterLine
private abbrev S (g : ℂ[X]) := TopCat.of (gaussianPrincipalAnalyticParameter g)
private abbrev T {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    {P : Polynomial ℚ} (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P) :=
  schemeAnalyticOpen (H.parameterOverComplex (S := A))
    ((H.parameterToBase (S := A)).left ⁻¹ᵁ PrimeSpectrum.basicOpen g)

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    {P : Polynomial ℚ} (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P)

private abbrev X := gaussianPrincipalTotalSpace Y g
private abbrev f := gaussianPrincipalRestrictedMap Y g

theorem gaussianHilbertPathParameter_eq (t : T Y g H) (c : ℂ)
    (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (ι : Over.mk (gaussianFiniteFamilyPoint c) ⟶ H.parameter)
    (hι : ι.left = t.val.left) :
    gaussianHilbertPathParameter Y g H t = gaussianAnalyticFibreParameter g c hc := by
  apply Subtype.ext
  change (gaussianAffineBaseOpenHomeomorph g _).val = finiteParameterPoint c
  rw [gaussianAffineBaseOpenHomeomorph_val]
  apply Over.OverMorphism.ext
  change t.val.left ≫ (H.parameterToBase (S := A)).left ≫ finiteParameterChartOver.left =
    (finiteParameterPoint c).left
  rw [← hι,← Category.assoc]
  exact (congrArg (fun m => m ≫ finiteParameterChartOver.left) ι.w).trans (gaussianFiniteFamilyPoint_over c)

variable [LocallyPathConnectedSpace (X Y g)] [StronglyLocallyContractibleSpace (X Y g)] [MetrizableSpace (X Y g)]
  (J : InjectiveResolution (constantRationalSheaf (X Y g)))
  (τ : LocalSystemPathTransport (flatFamilyR4 (f Y g)))

private def fibreComparisonAt {s s' : S g} (h : s = s') (F : Variety)
    (α : F.analyticSpace ≃ₜ fiberSpace (f Y g) s') :
    F.analyticSpace ≃ₜ fiberSpace (f Y g) s :=
  Eq.ndrec (motive := fun x => F.analyticSpace ≃ₜ fiberSpace (f Y g) x) α h.symm

private def compactStalkAt {s s' : S g} (h : s = s') (w : directImageStalk (f Y g) 4 s') :
    directImageStalk (f Y g) 4 s :=
  Eq.ndrec (motive := fun x => ↑(directImageStalk (f Y g) 4 x)) w h.symm

private theorem fibreReadoutAt {s s' : S g} (h : s = s') (F : Variety)
    (α : F.analyticSpace ≃ₜ fiberSpace (f Y g) s') (w : directImageStalk (f Y g) 4 s') :
    flatHilbertFibreReadout (f Y g) J s F (fibreComparisonAt Y g h F α) (compactStalkAt Y g h w) =
      flatHilbertFibreReadout (f Y g) J s' F α w := by
  subst s
  rfl

private theorem fibreInclusionAt {s s' : S g} (h : s = s') (F : Variety)
    (α : F.analyticSpace ≃ₜ fiberSpace (f Y g) s') (x : F.analyticSpace) :
    fiberInclusion (f Y g) s (fibreComparisonAt Y g h F α x) = fiberInclusion (f Y g) s' (α x) := by
  subst s
  rfl

private theorem readout_transport_to_fixed_endpoints {s₀ s₁ s₀' s₁' : S g}
    (h₀ : s₀ = s₀') (h₁ : s₁ = s₁') (F : Variety)
    (α : F.analyticSpace ≃ₜ fiberSpace (f Y g) s₁') (u : F.rationalCohomology 4)
    (η : Path.Homotopic.Quotient s₀ s₁) (w : directImageStalk (f Y g) 4 s₀')
    (h : flatHilbertFibreReadout (f Y g) J s₁ F (fibreComparisonAt Y g h₁ F α)
      (τ.along η (compactStalkAt Y g h₀ w)) = u) :
    ∃ r : Path.Homotopic.Quotient s₀' s₁',
      flatHilbertFibreReadout (f Y g) J s₁' F α (τ.along r w) = u := by
  subst s₀
  subst s₁
  exact ⟨η,h⟩

/-- The two endpoint maps into the relative Hilbert scheme are actual
complex points of the path. The output uses the same geometric fibre
comparison as the compact Gaussian Leray argument. -/
theorem exists_gaussianHilbertEndpointTransport
    (flatTransport : ClassicalFlatHilbertSurfaceParallelTransport)
    (hSmooth : Smooth (Y.parameter.left ∣_ (gaussianPrincipalParameterOpen g).opensRange))
    (hτ : IsLocalSectionTransport τ)
    (t₀ t₁ : T Y g H) (η : Path.Homotopic.Quotient t₀ t₁)
    (c : Bool → ℂ)
    (hc : ∀ i, schemeComplexPoints.underlying (finiteParameterPoint (c i)) ∈
      (gaussianPrincipalParameterOpen g).opensRange)
    (F : ∀ i, GaussianSmoothFibre Y (c i))
    (ι : ∀ i, Over.mk (gaussianFiniteFamilyPoint (c i)) ⟶ H.parameter)
    (hι : ∀ i, (ι i).left = (if i then t₁ else t₀).val.left)
    (hSurface : ∃ D : DimensionCycleSupport (F false).F 2,
      Hilbert.Functor.pullbackFamily _ (ι false) H.universal =
        hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint (c false))
          (F false).hilbertFibreIso (F false).hilbertFibreIso_over D)
    (w : directImageStalk (f Y g) 4 (gaussianAnalyticFibreParameter g (c false) (hc false)))
    (hw : flatHilbertFibreReadout (f Y g) J _ (F false).F
      (gaussianSmoothFibreAnalyticComparison Y g (c false) (hc false) (F false)) w =
      hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint (c false)) (F false).hilbertFibreIso (F false).dimension
        (Hilbert.Functor.pullbackFamily _ (ι false) H.universal)) :
    ∃ r : Path.Homotopic.Quotient (gaussianAnalyticFibreParameter g (c false) (hc false))
        (gaussianAnalyticFibreParameter g (c true) (hc true)),
      flatHilbertFibreReadout (f Y g) J _ (F true).F
        (gaussianSmoothFibreAnalyticComparison Y g (c true) (hc true) (F true)) (τ.along r w) =
      hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint (c true)) (F true).hilbertFibreIso (F true).dimension
        (Hilbert.Functor.pullbackFamily _ (ι true) H.universal) := by
  let t := fun i : Bool => if i then t₁ else t₀
  let k := gaussianHilbertPathParameter Y g H
  let z := fun i => k (t i)
  let u (i : Bool) := hilbertFibreSurfaceClass (gaussianFiniteFamilyPoint (c i))
    (F i).hilbertFibreIso (F i).dimension (Hilbert.Functor.pullbackFamily _ (ι i) H.universal)
  have hz (i : Bool) : z i = gaussianAnalyticFibreParameter g (c i) (hc i) :=
    gaussianHilbertPathParameter_eq Y g H (t i) (c i) (hc i) (ι i) (hι i)
  let β (i : Bool) := gaussianSmoothFibreAnalyticComparison Y g (c i) (hc i) (F i)
  let α (i : Bool) : (F i).F.analyticSpace ≃ₜ fiberSpace (f Y g) (z i) :=
    fibreComparisonAt Y g (hz i) (F i).F (β i)
  let w₀ : directImageStalk (f Y g) 4 (z false) :=
    compactStalkAt Y g (hz false) w
  have hα (i : Bool) (x : (F i).F.analyticSpace) :
      ((gaussianAffineTotalOpenHomeomorph Y g).symm (fiberInclusion (f Y g) (z i) (α i x))).val.left =
        x.left ≫ (F i).hilbertFibreIso.hom ≫
          (prod.snd : Over.mk (gaussianFiniteFamilyPoint (c i)) ⨯ gaussianFiniteFamily Y ⟶
            gaussianFiniteFamily Y).left := by
    dsimp only [α]
    rw [fibreInclusionAt]
    exact gaussianAffineFibreComparison_inclusion Y g (c i) (hc i) (F i) x
  have hw₀ : flatHilbertFibreReadout (f Y g) J (z false) (F false).F (α false) w₀ = u false := by
    dsimp only [α,w₀]
    exact (fibreReadoutAt Y g J (hz false) (F false).F (β false) w).trans hw
  have h₁ := gaussianHilbertSurfaceTransport Y g H flatTransport hSmooth J τ hτ t₀ t₁ η
    (fun i => (F i).F) (fun i => (F i).dimension) (fun i => gaussianAffinePoint (c i)) ι hι
    (fun i => (F i).hilbertFibreIso) (fun i => (F i).hilbertFibreIso_over) α hα w₀ hSurface hw₀
  exact readout_transport_to_fixed_endpoints Y g J τ (hz false) (hz true) (F true).F (β true)
    (u true) (η.map k) w h₁

#print axioms gaussianHilbertPathParameter_eq
#print axioms exists_gaussianHilbertEndpointTransport

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
