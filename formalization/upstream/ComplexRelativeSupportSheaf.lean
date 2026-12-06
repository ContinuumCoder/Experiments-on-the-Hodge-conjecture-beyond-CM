import MumfordUpstream.ComplexSingularSupportForget
import MumfordUpstream.ComplexNormalChartStalk
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSupportedNaturality
import OAI.AlgebraicTopology.Cohomology.Singular.SupportedStalk

/-! Sheafification of the actual relative Betti presheaf on a metrizable space. -/

namespace MumfordUpstream.ComplexRelativeSupportSheaf

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private abbrev C := ModuleCat.{0} ℂ
private abbrev coeff := ModuleCat.of ℂ ℂ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev P (X : TopCat.{0}) (U : Opens X) (n : ℕ) :=
  RelativeOpenSupport.relativeCohomologyPresheaf coeff X (U : Set X) n
private abbrev K (X : TopCat.{0}) (U : Opens X) :=
  supportedSingularSheafComplex coeff X U

local instance (X : TopCat.{0}) : HasSheafify (J X) C := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private def sheafifySectionCohomology {X : TopCat.{0}}
    (L : CochainComplex (X.Sheaf C) ℕ) (n : ℕ) :
    (presheafToSheaf (J X) C).obj (SheafSections.sheafSectionCohomologyPresheaf L n) ≅
      L.homology n := by
  let F := presheafToSheaf (J X) C
  let : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits (presheafToSheaf (J X) C))
  let : PreservesFiniteColimits F := inferInstanceAs (PreservesFiniteColimits (presheafToSheaf (J X) C))
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  let : (sheafToPresheaf (J X) C).Additive := Functor.additive_of_preserves_binary_products _
  let F₀ := SheafSections.sheafUnderlyingCochainComplex L
  let e := @asIso _ _ _ _ (sheafificationAdjunction (J X) C).counit
    (sheafification_reflective (J := J X) (D := C))
  let G := HomologicalComplex.homologyFunctor (X.Sheaf C) (.up ℕ) n
  let E := (NatIso.mapHomologicalComplex e (.up ℕ)).app L
  exact F.mapIso (Stalk.openCohomologyPresheafIso F₀ n) ≪≫ ((F₀.sc n).mapHomologyIso F).symm ≪≫ G.mapIso E

/-- The supported cohomology sheaf is the sheafification of the native
relative singular cohomology presheaf. -/
def relativeToSingularSupportedCohomology (X : TopCat.{0}) [MetrizableSpace X]
    (U : Opens X) (n : ℕ) :
    (presheafToSheaf (J X) C).obj (P X U n) ≅ (K X U).homology n :=
  (presheafToSheaf (J X) C).mapIso
    (RelativeSupportedNaturality.relativeSupportedCohomologyPresheafIso ℂ X U n) ≪≫
      sheafifySectionCohomology (K X U) n

/-- The supported cohomology sheaf has zero sections if its actual
relative-cohomology neighborhood colimit vanishes at every point. -/
theorem supportedCohomology_isZero_of_stalk (X : TopCat.{0}) [MetrizableSpace X]
    (U : Opens X) (n : ℕ)
    (h : ∀ x : X, IsZero (colimit
      (RelativeStalk.relativeNeighborhoodCohomology coeff X (U : Set X) x n))) :
    IsZero ((K X U).homology n) := by
  apply (IsZero.iff_id_eq_zero _).2
  let F := (K X U).homology n
  apply Sheaf.hom_ext
  ext V s
  apply TopCat.Presheaf.section_ext F V.unop
  intro x hx
  let e := SupportedStalk.supportedHomologySheafStalkRelativeIso ℂ X U x n
  let := ModuleCat.subsingleton_of_isZero (e.isZero_iff.mpr (h x))
  exact Subsingleton.elim _ _

open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteComplexLocalPurity.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open MumfordUpstream.RelativeBettiCoefficientExtension
open MumfordUpstream.ComplexNormalChartCohomology

private theorem complexPlaneRelative_isZero (n : ℕ) (hn : n ≠ 2) :
    IsZero (relativeSingularCohomology coeff (TopCat.of ℂ) ({0}ᶜ : Set ℂ) n) := by
  let Q := ModuleCat.of ℚ ℚ
  let B := TopCat.of ℂ
  let U : Set B := {0}ᶜ
  let A := relativeSingularCohomology Q B U n
  have h : IsZero A :=
    finiteComplexLocalCohomology_isZero ℂ n (by simpa only [Module.finrank_self, mul_one] using hn)
  let : Subsingleton A := ModuleCat.subsingleton_of_isZero h
  let : Module.Finite ℚ A := Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] A)
    (fun x => ⟨0, Subsingleton.elim _ _⟩)
  let e := relativeCohomologyCoefficientEquiv ℂ B U n
  exact ModuleCat.isZero_iff_subsingleton.mpr e.symm.injective.subsingleton

/-- A closed real analytic normal pair with complex normal line has its
ordinary complex supported cohomology sheaf concentrated in degree two. -/
theorem relativeSupportSheaf_isZero_of_normalCharts {M X : Type} [TopologicalSpace X]
    [MetrizableSpace X]
    (f : M → X) (U : Opens (TopCat.of X)) (hU : (U : Set X) = (Set.range f)ᶜ)
    (chart : ∀ x : M, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nonempty (ImmersionNormalPair E ℂ f x))
    (n : ℕ) (hn : n ≠ 2) : IsZero ((K (TopCat.of X) U).homology n) := by
  apply supportedCohomology_isZero_of_stalk
  intro x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨E,_,_,⟨N⟩⟩ := chart y
    let e := normalChartComplexRelativeCochainStalkIso N n ≪≫
      RelativeStalk.relativeSheafStalkCohomologyIso coeff (TopCat.of X) (Set.range f)ᶜ (f y) n
    rw [hU]
    exact e.isZero_iff.mp (complexPlaneRelative_isZero n hn)
  · let e := SupportedStalk.supportedHomologySheafStalkRelativeIso ℂ (TopCat.of X) U x n
    have hxU : x ∈ U := by
      change x ∈ (U : Set X)
      rw [hU]
      exact hx
    exact e.isZero_iff.mp (supportedSingularSheaf_cohomologySheaf_stalk_isZero_of_mem
      coeff U x hxU n)

theorem relativeSupportSheaf_isZero_of_chart {M X E : Type} [TopologicalSpace X]
    [MetrizableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : M → X) (U : Opens (TopCat.of X)) (hU : (U : Set X) = (Set.range f)ᶜ)
    (chart : ∀ x : M, Nonempty (ImmersionNormalPair E ℂ f x))
    (n : ℕ) (hn : n ≠ 2) : IsZero ((K (TopCat.of X) U).homology n) :=
  relativeSupportSheaf_isZero_of_normalCharts f U hU
    (fun x => ⟨E,inferInstance,inferInstance,chart x⟩) n hn

#print axioms relativeToSingularSupportedCohomology
#print axioms supportedCohomology_isZero_of_stalk
#print axioms relativeSupportSheaf_isZero_of_chart

end
end MumfordUpstream.ComplexRelativeSupportSheaf

