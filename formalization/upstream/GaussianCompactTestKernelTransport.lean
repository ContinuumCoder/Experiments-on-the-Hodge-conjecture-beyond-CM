import MumfordUpstream.GaussianCoefficientMonodromyTransport
import MumfordUpstream.GaussianClassicalLocalSystems
import MumfordUpstream.LocalSystemTransportNaturality
import MumfordUpstream.GaussianPrincipalMonodromy

/-! The joint kernel of the actual compact tests is stable under the
loops of the larger parameter open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace Polynomial
open Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.LocalSystemOpenTransport MumfordUpstream.LocalSystemTransportNaturality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev S (g : ℂ[X]) := (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g)
private abbrev ST {S : TopCat.{0}} (s : S) := rationalStalkFunctor s
private abbrev L {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) :=
  flatFamilyR4 (gaussianPrincipalRestrictedMap Y g)

/-- A joint vanishing condition at the smaller stalk is monodromy
invariant on the larger base because its loops lift up to homotopy. -/
theorem gaussianCompactTestKernel_transport_loops
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]} (h : d ∣ g)
    (hg : g ≠ 0) (remove : FundamentalGroupSurjectionAfterFiniteRemoval)
    (s : S g) (hd : HasLocalGermBasis (L Y d)) (hg₀ : HasLocalGermBasis (L Y g))
    (Td : LocalSystemPathTransport (L Y d)) (Tg : LocalSystemPathTransport (L Y g))
    (hTd : IsLocalSectionTransport Td) (hTg : IsLocalSectionTransport Tg)
    {I : Type} (A : I → RationalSheaves (S g)) (b : ∀ i, L Y g ⟶ A i)
    (hA : ∀ i, HasLocalGermBasis (A i))
    (T : ∀ i, LocalSystemPathTransport (A i)) (hT : ∀ i, IsLocalSectionTransport (T i)) :
    let t := gaussianPrincipalParameterInclusionOfDvd h s
    let e := gaussianCompactFourStalkIso Y h s
    ∀ (η : Path.Homotopic.Quotient t t) (x : (ST t).obj (L Y d)),
      (∀ i, (ST s).map (b i) (e.hom x) = 0) →
      ∀ i, (ST s).map (b i) (e.hom (Td.along η x)) = 0 := by
  intro t e η x hx i
  let _ : LocallyPathConnectedSpace (S g) := gaussianPrincipalParameter_locallyPathConnected g
  let j := gaussianPrincipalParameterInclusionOfDvd h
  let hj := gaussianPrincipalParameterInclusionOfDvd_isOpenEmbedding h
  let γ : FundamentalGroup (S d) t := FundamentalGroup.fromPath η
  obtain ⟨δ,hδ⟩ := gaussianAnalyticParameter_fundamentalGroup_surjective remove hg h s γ
  have hp : δ.toPath.map j.hom = η := by
    rw [← transportPath_map j s δ]
    exact congrArg FundamentalGroup.toPath hδ
  have hn := transport_natural_open hj (L Y d) (L Y g)
    (gaussianCompactFourOpenRestrictionIso Y h) hd Td Tg hTd hTg δ.toPath (e.hom x)
  change e.inv (Tg.along δ.toPath (e.hom x)) = Td.along (δ.toPath.map j.hom) (e.inv (e.hom x)) at hn
  rw [hp, Iso.hom_inv_id_apply] at hn
  have he : e.hom (Td.along η x) = Tg.along δ.toPath (e.hom x) := by
    exact (congrArg (fun u => e.hom u) hn.symm).trans
      (Iso.inv_hom_id_apply e (Tg.along δ.toPath (e.hom x)))
  calc
    (ST s).map (b i) (e.hom (Td.along η x)) =
        (ST s).map (b i) (Tg.along δ.toPath (e.hom x)) :=
      congrArg (fun u => (ST s).map (b i) u) he
    _ = (T i).along δ.toPath ((ST s).map (b i) (e.hom x)) :=
      transport_natural_morphism (b i) hg₀ (hA i) Tg (T i) hTg (hT i) δ.toPath (e.hom x)
    _ = 0 := (congrArg ((T i).along δ.toPath) (hx i)).trans (map_zero _)

#print axioms gaussianCompactTestKernel_transport_loops

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
