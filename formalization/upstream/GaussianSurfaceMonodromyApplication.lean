import MumfordUpstream.GaussianClassicalLocalSystems
import MumfordUpstream.GaussianSurfaceMonodromySplit

/-! Complete the finite-monodromy splitting of the actual sum of
surface classes, using continuation on the two principal opens. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev V (g : ℂ[X]) := (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g)
private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s

local instance gaussianSurfaceApplicationBiproducts (X : TopCat.{0}) :
    HasFiniteBiproducts (RationalSheaves X) := HasFiniteBiproducts.of_hasFiniteProducts

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]}
    {I : Type} [Fintype I] (C : I → GaussianSurfaceCover g)
    (u : ∀ i, GaussianSurfaceAction Y g (C i))

theorem mem_surfaceCoefficientSum_stalk_range (s : V g)
    (i : I) {x : (ST s).obj (gaussianOddCoefficient Y g)}
    (hx : x ∈ ((ST s).map (gaussianSurfaceOddCoefficient Y g (C i) (u i))).hom.range) :
    x ∈ ((ST s).map (gaussianSurfaceCoefficientSum Y g C u)).hom.range := by
  obtain ⟨a,ha⟩ := hx
  let F := fun j : I => (C j).coefficient
  let q := fun j : I => gaussianSurfaceOddCoefficient Y g (C j) (u j)
  have h := (ST s).congr_map (biproduct.ι_desc q i)
  rw [(ST s).map_comp] at h
  exact ⟨(ST s).map (biproduct.ι F i) a,(ConcreteCategory.congr_hom h a).trans ha⟩

theorem gaussianSurfaceCoefficientSplit_of_hilbert_paths
    (hd : d ≠ 0) (hg : g ≠ 0) (hdg : d ∣ g) (s : V g)
    (remove : FundamentalGroupSurjectionAfterFiniteRemoval)
    (Md : LocalSystemMonodromy (V d)) (Mg : LocalSystemMonodromy (V g))
    (hCd : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y d))
    (hMd : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d))
    (hCg : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g))
    (hMg : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g))
    (a : V d) (v : I → (ST a).obj (gaussianOddCoefficient Y d))
    (hv : Submodule.span ℚ (Set.range v) = ⊤) :
    let hLd := gaussianOddCoefficientLocalSystem Y d hCd hMd
    let Td := Md.transport (gaussianOddCoefficient Y d) hLd
    (∀ i, ∃ r : Path.Homotopic.Quotient a (gaussianPrincipalParameterInclusionOfDvd hdg s),
      (gaussianOddCoefficientStalkIso Y hdg s).hom (Td.along r (v i)) ∈
        ((ST s).map (gaussianSurfaceOddCoefficient Y g (C i) (u i))).hom.range) →
    hasCoefficientSplit Y g C u := by
  classical
  intro hLd Td hTransport
  let : LocallyPathConnectedSpace (V g) := gaussianPrincipalParameter_locallyPathConnected g
  let hLg := gaussianOddCoefficientLocalSystem Y g hCg hMg
  let Tg := Mg.transport (gaussianOddCoefficient Y g) hLg
  let σ := gaussianLargerMonodromyOnRestrictedStalk Y hdg Td s
  let e := (gaussianOddCoefficientStalkIso Y hdg s).toLinearEquiv
  have hσ (k : FundamentalGroup (V d) (gaussianPrincipalParameterInclusionOfDvd hdg s)) (x : (ST _).obj
      (gaussianOddCoefficient Y d)) : σ k (e x) = e (Td.along k.toPath x) := by
    change e (Td.along k.toPath (e.symm (e x))) = e (Td.along k.toPath x)
    rw [e.symm_apply_apply]
  have hRestrict := gaussianOddCoefficientFrame_restriction Y hdg Td Tg hLd
    (Md.continuation _ hLd) (Mg.continuation _ hLg) s (Mg.frame s) hLg (Mg.loop s _ hLg)
  choose r hr using hTransport
  exact gaussianSurfaceCoefficientSplit_of_parallel_transports Y hd hg hdg s remove (Mg.frame s)
    (Mg.finiteCover s) C u hCg hMg Td σ hσ hRestrict a v hv r
    (fun i => mem_surfaceCoefficientSum_stalk_range Y C u s i (hr i))

#print axioms mem_surfaceCoefficientSum_stalk_range
#print axioms gaussianSurfaceCoefficientSplit_of_hilbert_paths

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
