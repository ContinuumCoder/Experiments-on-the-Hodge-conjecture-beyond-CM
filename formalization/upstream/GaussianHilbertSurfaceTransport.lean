import MumfordUpstream.FlatHilbertSurfaceTransport
import MumfordUpstream.GaussianAffineFamilyPoints

/-! Apply flat-cycle transport to the literal smooth open of the
Gaussian Hilbert family, using the compact principal-open Betti model. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev A := gaussianAffineParameterLine

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])
    {P : Polynomial ℚ} (H : ProjectiveHilbertFamily (gaussianFiniteFamilyProjectivePresentation Y) P)

private abbrev b := H.parameterToBase (S := A)
private abbrev f := gaussianAffineParameter Y
private abbrev T := schemeAnalyticOpen (H.parameterOverComplex (S := A)) ((b Y H).left ⁻¹ᵁ PrimeSpectrum.basicOpen g)
private abbrev X := gaussianPrincipalTotalSpace Y g
private abbrev S := TopCat.of (gaussianPrincipalAnalyticParameter g)
private abbrev v := gaussianPrincipalRestrictedMap Y g
private abbrev a := (gaussianAffineTotalOpenHomeomorph Y g).symm
private abbrev e₀ := (gaussianAffineBaseOpenHomeomorph g).symm

def gaussianHilbertPathParameter : C(T Y g H,S g) :=
  (⟨(e₀ g).symm,(e₀ g).symm.continuous⟩ : C(gaussianAffineBaseOpen g,S g)).comp
    (flatHilbertParameterMapOnOpen (b Y H) (PrimeSpectrum.basicOpen g))

private theorem analyticFamily_compatibility (x : X Y g) :
    (e₀ g (v Y g x)).val = schemeComplexPoints.map (f Y) (a Y g x).val := by
  have h := gaussianAffineOpenParameterMap_compatibility Y g (a Y g x)
  change gaussianAffineBaseOpenHomeomorph g (gaussianAffineOpenParameterMap Y g (a Y g x)) =
    v Y g ((gaussianAffineTotalOpenHomeomorph Y g) (a Y g x)) at h
  rw [(gaussianAffineTotalOpenHomeomorph Y g).apply_symm_apply] at h
  have q := congrArg (e₀ g) h
  rw [(gaussianAffineBaseOpenHomeomorph g).symm_apply_apply] at q
  exact congrArg Subtype.val q.symm

local instance gaussianHilbertDerived (A : TopCat.{0}) : HasDerivedCategory (RationalSheaves A) :=
  HasDerivedCategory.standard _

/-- Along the actual Hilbert path the degree-four stalk readout
transports the native fundamental class of one fibre to the other. -/
theorem gaussianHilbertSurfaceTransport
    (flatTransport : ClassicalFlatHilbertSurfaceParallelTransport)
    (hSmooth : Smooth (Y.parameter.left ∣_ (gaussianPrincipalParameterOpen g).opensRange))
    [LocallyPathConnectedSpace (X Y g)] [StronglyLocallyContractibleSpace (X Y g)] [MetrizableSpace (X Y g)]
    (J : InjectiveResolution (constantRationalSheaf (X Y g)))
    (τ : LocalSystemPathTransport (flatFamilyR4 (v Y g))) (hτ : IsLocalSectionTransport τ) :
    ∀ (t₀ t₁ : T Y g H) (η : Path.Homotopic.Quotient t₀ t₁)
        (F : Bool → Variety) (d : ∀ i, (F i).complexDimension = 4),
        let t := fun i : Bool => if i then t₁ else t₀
        let k := gaussianHilbertPathParameter Y g H
        let z := fun i => k (t i)
        ∀ (s : Bool → schemeComplexPoints A)
          (p₀ : ∀ i, Over.mk (s i).left ⟶ H.parameter)
          (_ : ∀ i, (p₀ i).left = (t i).val.left)
          (e : ∀ i, (F i).carrier ≅ Hilbert.Functor.ambient (gaussianFiniteFamily Y) (Over.mk (s i).left))
          (he : ∀ i, (e i).hom ≫ Hilbert.Functor.ambientProjection (gaussianFiniteFamily Y) (Over.mk (s i).left) =
            (F i).structureMap)
          (α : ∀ i, (F i).analyticSpace ≃ₜ fiberSpace (v Y g) (z i))
          (_ : ∀ i (x : (F i).analyticSpace),
            (a Y g (fiberInclusion (v Y g) (z i) (α i x))).val.left =
              x.left ≫ (e i).hom ≫
                (Limits.prod.snd : (Over.mk (s i).left ⨯ gaussianFiniteFamily Y) ⟶ gaussianFiniteFamily Y).left)
          (w : directImageStalk (v Y g) 4 (z false)),
          (∃ D : DimensionCycleSupport (F false) 2,
            Hilbert.Functor.pullbackFamily (gaussianFiniteFamily Y) (p₀ false) H.universal =
              hilbertFamilyOfCycleSupport (s false).left (e false) (he false) D) →
          flatHilbertFibreReadout (v Y g) J (z false) (F false) (α false) w =
            flatHilbertClassAt (f Y) (b Y H) H.universal (s false) (p₀ false) (F false) (e false) (d false) →
          flatHilbertFibreReadout (v Y g) J (z true) (F true) (α true)
            (τ.along (Path.Homotopic.Quotient.map η k) w) =
            flatHilbertClassAt (f Y) (b Y H) H.universal (s true) (p₀ true) (F true) (e true) (d true) := by
  have hProper : IsProper (f Y).left := (gaussianFiniteFamilyProjectivePresentation Y).proper
  exact flatTransport (f Y) (b Y H) (PrimeSpectrum.basicOpen g)
    (gaussianAffineParameter_smoothRestrict Y g hSmooth) hProper ⟨gaussianFiniteFamilyProjectivePresentation Y⟩
    H.universal (v Y g) (a Y g) (e₀ g) (analyticFamily_compatibility Y g) J τ hτ

#print axioms gaussianHilbertSurfaceTransport

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
