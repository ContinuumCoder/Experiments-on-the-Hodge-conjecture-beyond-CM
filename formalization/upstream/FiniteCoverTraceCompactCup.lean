import MumfordUpstream.FiniteCoverRelativeTrace
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCohomologyCup

/-! # Projection formula with actual compact supports for a finite cover -/

namespace MumfordUpstream.FiniteCoverTraceCompactCup

open CategoryTheory TopologicalSpace
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverRelativeTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCochainHomotopy.Cohomology
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCup.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeCupCohomology.Cycles
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCohomologyCup.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev cochains (Z : TopCat.{0}) := Basic.singularCochains Q Z

variable {E X : TopCat.{0}} [T2Space X] {p : E ⟶ X} (P : FiniteCover p)

private abbrev image (K : Compacts E) := Compacts.map p p.hom.continuous K
private abbrev kc {Z : TopCat.{0}} (K : Compacts Z) := compactSupportCochainStage Q Z K
private abbrev inc {Z : TopCat.{0}} (K : Compacts Z) := compactSupportCochainStageInclusion Q Z K
private abbrev cup {Z : TopCat.{0}} (K : Compacts Z) :=
  relativeAbsoluteCupWith Z (K : Set Z)ᶜ (M := Q) (N := Q) (L := Q) (LinearMap.mul ℚ ℚ)

private theorem stage_inclusion_apply (K : Compacts E) (r : ℕ) (a : (kc K).X r) :
    (inc (image (p := p) K)).f r ((compactStageTrace P K).f r a) =
      traceDegree P r ((inc K).f r a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (compactStageTrace_inclusion P K) r) a

/-- At every compact stage the projection formula holds before taking cohomology.
The relative left factor is sent to its actual compact image under the cover. -/
theorem stageTrace_cup_pullback (K : Compacts E) (r s : ℕ) (a : (kc K).X r)
    (b : (cochains X).X s) :
    (compactStageTrace P K).f (r+s) (cup K r s a ((Functor.singularPullback Q p).f s b)) =
      cup (image (p := p) K) r s ((compactStageTrace P K).f r a) b := by
  apply relativeCochainInclusion_injective Q X ((image (p := p) K : Compacts X) : Set X)ᶜ (r+s)
  change (inc (image (p := p) K)).f (r+s) _ = (inc (image (p := p) K)).f (r+s) _
  rw [stage_inclusion_apply, relativeAbsoluteCupWith_inclusion, relativeAbsoluteCupWith_inclusion,
    stage_inclusion_apply]
  exact traceDegree_cup_pullback P r s ((inc K).f r a) b

private theorem stageCohomologyTrace_cup_pullback (K : Compacts E) (r s : ℕ)
    (a : (kc K).homology r) (b : (cochains X).homology s) :
    HomologicalComplex.homologyMap (compactStageTrace P K) (r+s)
        (relativeAbsoluteCohomologyCup (R := ℚ) E (K : Set E)ᶜ r s a
          (Functor.singularCohomologyPullback Q p s b)) =
      relativeAbsoluteCohomologyCup (R := ℚ) X ((image (p := p) K : Compacts X) : Set X)ᶜ r s
        (HomologicalComplex.homologyMap (compactStageTrace P K) r a) b := by
  obtain ⟨a, rfl⟩ := cochainClass_surjective (kc K) r a
  obtain ⟨b, rfl⟩ := cochainClass_surjective (cochains X) s b
  simp only [Functor.singularCohomologyPullback, cochainClass_naturality,
    relativeAbsoluteCohomologyCup_class_class]
  congr 1
  apply Subtype.ext
  exact stageTrace_cup_pullback P K r s a.val b.val

@[reassoc]
private theorem trace_stage_homology (K : Compacts E) (r : ℕ) :
    compactSupportCohomologyι Q E K r ≫ HomologicalComplex.homologyMap (compactTrace P) r =
      HomologicalComplex.homologyMap (compactStageTrace P K) r ≫
        compactSupportCohomologyι Q X (image (p := p) K) r := by
  change HomologicalComplex.homologyMap (compactSupportCochainι Q E K) r ≫ _ =
    _ ≫ HomologicalComplex.homologyMap (compactSupportCochainι Q X (image (p := p) K)) r
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    compactTrace_stage]

/-- Exact projection formula for the cover trace, with relative cup products on
the actual filtered colimit over compact subsets. -/
theorem compactTrace_rightCup (r s : ℕ) (b : (cochains X).homology s)
    (a : compactSupportedCohomology Q E r) :
    HomologicalComplex.homologyMap (compactTrace P) (r+s)
        (compactCohomologyRightCup E r s (Functor.singularCohomologyPullback Q p s b) a) =
      compactCohomologyRightCup X r s b
        (HomologicalComplex.homologyMap (compactTrace P) r a) := by
  obtain ⟨K, a, rfl⟩ := compactSupportedCohomology_exists_stage Q E r a
  have ht₁ := ConcreteCategory.congr_hom (trace_stage_homology P K r) a
  have ht₂ := ConcreteCategory.congr_hom (trace_stage_homology P K (r+s))
    (relativeAbsoluteCohomologyCup (R := ℚ) E (K : Set E)ᶜ r s a
      (Functor.singularCohomologyPullback Q p s b))
  simp only [ConcreteCategory.comp_apply] at ht₁ ht₂
  rw [ht₁, compactCohomologyRightCup_stage, compactCohomologyRightCup_stage, ht₂,
    stageCohomologyTrace_cup_pullback]

#print axioms compactTrace_rightCup

end

end MumfordUpstream.FiniteCoverTraceCompactCup
