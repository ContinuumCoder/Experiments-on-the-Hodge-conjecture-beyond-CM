import MumfordUpstream.GaussianRelativeProjectiveHilbert
import MumfordUpstream.CurveSurfaceHilbertFamily
import MumfordUpstream.CurveFiberHilbertParameter

/-! At one parameter of the literal Gaussian pencil, the Tate fibre
basis consists of actual surface supports lying on dominating relative
Hilbert components. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev A := Spec (.of ℂ[X])
private abbrev C := Spec (.of ℂ)

set_option genSizeOf false in
set_option genInjectivity false in
/-- An identified smooth projective fibre of the original quotient. -/
structure RationallyConnectedFourfoldModel {X : Scheme} (x : X ⟶ C) where
  F : Variety
  iso : F.carrier ≅ X
  above : iso.hom ≫ x = F.structureMap
  dimension : F.complexDimension = 4
  rationallyConnected : RationallyConnected F

abbrev GaussianSmoothFibre {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (z : ℂ) :=
  RationallyConnectedFourfoldModel (pullback.snd Y.parameter.left (finiteParameterPoint z).left)

/-- The chosen fibre and the native Hilbert fibre have the same complex
structure morphism. -/
def GaussianSmoothFibre.hilbertFibreIso {p : IncidenceIndex → ℂ} {Y : GaussianQuotientFamily p}
    {z : ℂ} (F : GaussianSmoothFibre Y z) :
    F.F.carrier ≅ Hilbert.Functor.ambient (gaussianFiniteFamily Y) (Over.mk (gaussianFiniteFamilyPoint z)) :=
  F.iso ≪≫ (gaussianFiniteFibreIso Y z).symm

theorem GaussianSmoothFibre.hilbertFibreIso_over {p : IncidenceIndex → ℂ} {Y : GaussianQuotientFamily p}
    {z : ℂ} (F : GaussianSmoothFibre Y z) :
    F.hilbertFibreIso.hom ≫
      Hilbert.Functor.ambientProjection (gaussianFiniteFamily Y) (Over.mk (gaussianFiniteFamilyPoint z)) =
      F.F.structureMap := by
  change (F.iso.hom ≫ (gaussianFiniteFibreIso Y z).inv) ≫ _ = _
  rw [Category.assoc, ← gaussianFiniteFibreIso_projection, Iso.inv_hom_id_assoc]
  exact F.above

/-- A surface on the specified actual fibre lies on a dominating
component and its classifying universal family restricts to exactly
that surface. -/
def SurfaceHilbertMultisection {p : IncidenceIndex → ℂ} {Y : GaussianQuotientFamily p}
    {z : ℂ} (F : GaussianSmoothFibre Y z) (D : DimensionCycleSupport F.F 2) : Prop :=
  let B := gaussianFiniteFamilyProjectivePresentation Y
  let T := Over.mk (gaussianFiniteFamilyPoint z)
  ∃ (P : Polynomial ℚ) (a : T ⟶ (projectiveHilbertFamily B P).parameter)
    (G : (projectiveHilbertFamily B P).Components),
    a.left (⊥ : PrimeSpectrum ℂ) ∈ G.val ∧
      Hilbert.Functor.pullbackFamily _ a (projectiveHilbertFamily B P).universal =
        hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint z) F.hilbertFibreIso F.hilbertFibreIso_over D ∧
      ∃ (R : IrreducibleCloseds (reducedSupportScheme ((projectiveHilbertFamily B P).componentSupport G)))
        (U : A.Opens), genericPoint A ∈ U ∧
        IsFinite ((reducedSupportι R ≫ (projectiveHilbertFamily B P).componentMap G) ∣_ U) ∧
        Etale ((reducedSupportι R ≫ (projectiveHilbertFamily B P).componentMap G) ∣_ U) ∧
        Function.Surjective ((reducedSupportι R ≫ (projectiveHilbertFamily B P).componentMap G) ∣_ U)

/-- Choose one very general original parameter and spread every surface
of the chosen Tate basis in the *same* relative projective family. -/
theorem exists_gaussianSurfaceBasisWithHilbertMultisections {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
    (conteMurre : ConteMurreForRationallyConnectedFourfolds)
    (fiber : ∀ z : ℂ, g.eval z ≠ 0 → GaussianSmoothFibre Y z)
    (L : ℂ → ModuleCat.{0} ℚ) [∀ z, FiniteDimensional ℚ (L z)]
    (q : ∀ z (hz : g.eval z ≠ 0), (fiber z hz).F.rationalCohomology 4 →ₗ[ℚ] L z)
    (hq : ∀ z hz, ((fiber z hz).F.rationalHodgeClasses 2).map (q z hz) = ⊤) :
    ∃ (z : ℂ) (hz : g.eval z ≠ 0) (n : ℕ) (D : Fin n → DimensionCycleSupport (fiber z hz).F 2),
      LinearIndependent ℚ (fun i => q z hz (D i).rationalCycleClass) ∧
      Submodule.span ℚ (Set.range (fun i => q z hz (D i).rationalCycleClass)) = ⊤ ∧
      ∀ i, SurfaceHilbertMultisection (fiber z hz) (D i) := by
  obtain ⟨z,hz,hHilbert⟩ := exists_complexFiber_dominatingHilbertMultisection
    (gaussianFiniteFamilyProjectivePresentation Y) g hg
  let F := fiber z hz
  obtain ⟨n,D,hLin,hSpan⟩ := exists_surface_basis_of_rationallyConnected_fourfold_tate_quotient
    conteMurre F.F F.dimension F.rationallyConnected (q z hz) (hq z hz)
  refine ⟨z,hz,n,D,hLin,hSpan,fun i => ?_⟩
  exact hHilbert (hilbertFamilyOfCycleSupport (gaussianFiniteFamilyPoint z)
    F.hilbertFibreIso F.hilbertFibreIso_over (D i))

#print axioms exists_gaussianSurfaceBasisWithHilbertMultisections

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
