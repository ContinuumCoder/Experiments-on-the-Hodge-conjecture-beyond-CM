import MumfordUpstream.CurvePointedHilbertParameter
import MumfordUpstream.NormalizedHilbertMultisection
import MumfordUpstream.GaussianSurfaceMultisection

/-! The reduced curves used for the compact Gaussian correspondences
can be selected to retain the original Hilbert classifying points. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic
open Mumford.GenericMultisection
open MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev A := Spec (.of ℂ[X])

def PointedSurfaceHilbertMultisection {p : IncidenceIndex → ℂ} {Y : GaussianQuotientFamily p}
    {z : ℂ} (F : GaussianSmoothFibre Y z) (D : DimensionCycleSupport F.F 2) : Prop :=
  let B := gaussianFiniteFamilyProjectivePresentation Y
  let T := Over.mk (gaussianFiniteFamilyPoint z)
  ∃ (P : Polynomial ℚ) (a : T ⟶ (projectiveHilbertFamily B P).parameter)
    (G : (projectiveHilbertFamily B P).Components),
    let H := projectiveHilbertFamily B P
    a.left (⊥ : PrimeSpectrum ℂ) ∈ G.val ∧
      Hilbert.Functor.pullbackFamily _ a H.universal =
        hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint z) F.hilbertFibreIso F.hilbertFibreIso_over D ∧
      ∃ (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (U : A.Opens),
        let p := hilbertCurveMap H G R
        genericPoint A ∈ U ∧ IsFinite (p ∣_ U) ∧ Etale (p ∣_ U) ∧
          Function.Surjective (p ∣_ U) ∧ IsFinite p ∧
          ∃ s : Spec (.of ℂ) ⟶ reducedSupportScheme R, s ≫ hilbertCurveClassifying H G R = a.left

theorem exists_gaussianPointedSurfaceBasis {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
    (conteMurre : ConteMurreForRationallyConnectedFourfolds)
    (fiber : ∀ z : ℂ, g.eval z ≠ 0 → GaussianSmoothFibre Y z)
    (L : ℂ → ModuleCat.{0} ℚ) [∀ z, FiniteDimensional ℚ (L z)]
    (q : ∀ z (hz : g.eval z ≠ 0), (fiber z hz).F.rationalCohomology 4 →ₗ[ℚ] L z)
    (hq : ∀ z hz, ((fiber z hz).F.rationalHodgeClasses 2).map (q z hz) = ⊤) :
    ∃ (z : ℂ) (hz : g.eval z ≠ 0) (n : ℕ) (D : Fin n → DimensionCycleSupport (fiber z hz).F 2),
      LinearIndependent ℚ (fun i => q z hz (D i).rationalCycleClass) ∧
      Submodule.span ℚ (Set.range (fun i => q z hz (D i).rationalCycleClass)) = ⊤ ∧
      ∀ i, PointedSurfaceHilbertMultisection (fiber z hz) (D i) := by
  obtain ⟨z, hz, hHilbert⟩ := exists_complexFiber_pointedHilbertMultisection
    (gaussianFiniteFamilyProjectivePresentation Y) g hg
  let F := fiber z hz
  obtain ⟨n, D, hLin, hSpan⟩ := exists_surface_basis_of_rationallyConnected_fourfold_tate_quotient
    conteMurre F.F F.dimension F.rationallyConnected (q z hz) (hq z hz)
  refine ⟨z, hz, n, D, hLin, hSpan, fun i => ?_⟩
  exact hHilbert (hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint z)
    F.hilbertFibreIso F.hilbertFibreIso_over (D i))

def GaussianSurfaceMultisectionRetainsAnchor {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    {z : ℂ} {F : GaussianSmoothFibre Y z} {g : ℂ[X]} {D : DimensionCycleSupport F.F 2}
    (M : GaussianSurfaceMultisection Y F g D) : Prop :=
  let f := hilbertCurveMap M.hilbertFamily M.component M.multisection
  genericPoint A ∈ Set.range f ∧ IsFinite f ∧
    ∃ s : Spec (.of ℂ) ⟶ reducedSupportScheme M.multisection,
      s ≫ hilbertCurveClassifying M.hilbertFamily M.component M.multisection = M.point.left

theorem exists_completedGaussianPointedSurfaceMultisections {p : IncidenceIndex → ℂ}
    {Y : GaussianQuotientFamily p} {z : ℂ} (F : GaussianSmoothFibre Y z)
    {I : Type} [Finite I] (D : I → DimensionCycleSupport F.F 2)
    (hD : ∀ i, PointedSurfaceHilbertMultisection F (D i))
    (compactify : CompactifyFiniteEtaleCoverOfLine) (g₀ : ℂ[X]) (hg₀ : g₀ ≠ 0) :
    ∃ g : ℂ[X], g ≠ 0 ∧ g₀ ∣ g ∧
      ∀ i, ∃ M : GaussianSurfaceMultisection Y F g (D i), GaussianSurfaceMultisectionRetainsAnchor Y M := by
  classical
  let C := gaussianFiniteFamilyProjectivePresentation Y
  choose P a G hPoint hClass R U hGeneric hFinite hEt hSurj hFull s hs using hD
  let H (i : I) := projectiveHilbertFamily C (P i)
  let X (i : I) := reducedSupportScheme (R i)
  let f (i : I) : X i ⟶ A := hilbertCurveMap (H i) (G i) (R i)
  obtain ⟨g, hg, hgg, hCommon⟩ :=
    exists_commonFiniteEtalePrincipalOpen X f U hGeneric hFinite hEt hSurj g₀ hg₀
  refine ⟨g, hg, hgg, fun i => ?_⟩
  have hNew := hCommon i
  obtain ⟨E, ι, ν, hDim, hFin, hOpen, hEtale, hN, hComm, hPull⟩ :=
    exists_compactHilbertMultisection_etale_principal (H i) (G i) (R i) g hg compactify
      hNew.2.1 hNew.2.2.1 hNew.2.2.2
  let M : GaussianSurfaceMultisection Y F g (D i) :=
    ⟨P i, H i, a i, G i, R i, ⟨⟨E, ι, ν, hDim, hFin, hOpen, hEtale, hN, hComm, hPull⟩,
      hPoint i, hClass i⟩⟩
  refine ⟨M, ?_, hFull i, s i, hs i⟩
  obtain ⟨x, hx⟩ := hSurj i ⟨genericPoint A, hGeneric i⟩
  refine ⟨x.val, ?_⟩
  have he : (f i ∣_ U i) ≫ (U i).ι = ((f i) ⁻¹ᵁ U i).ι ≫ f i := morphismRestrict_ι (f i) (U i)
  exact (congrArg (fun f => f x) he).symm.trans (congrArg (U i).ι hx)

#print axioms exists_gaussianPointedSurfaceBasis
#print axioms exists_completedGaussianPointedSurfaceMultisections

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
