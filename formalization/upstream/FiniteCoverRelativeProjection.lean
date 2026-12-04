import MumfordUpstream.FiniteCoverRelativeTrace
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCohomologyCup
import OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback

/-! # Finite-cover projection formula against compactly supported tests -/

namespace MumfordUpstream.FiniteCoverRelativeProjection

open CategoryTheory TopologicalSpace
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverRelativeTrace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportColimit
open OAI.AlgebraicTopology.Duality.Poincare.ProperCompactSupportPullback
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
private abbrev kc {Z : TopCat.{0}} (K : Compacts Z) := compactSupportCochainStage Q Z K
private abbrev inc {Z : TopCat.{0}} (K : Compacts Z) := compactSupportCochainStageInclusion Q Z K
private abbrev cup {Z : TopCat.{0}} (K : Compacts Z) :=
  relativeAbsoluteCupWith Z (K : Set Z)ᶜ (M := Q) (N := Q) (L := Q) (LinearMap.mul ℚ ℚ)

variable {E X : TopCat.{0}} [T2Space X] {p : E ⟶ X} (P : FiniteCover p) (hp : IsProperMap p)

private abbrev preimage (K : Compacts X) := properCompactPreimage p hp K
private abbrev image (L : Compacts E) := Compacts.map p p.hom.continuous L

private theorem image_preimage_le (K : Compacts X) : image (p := p) (preimage hp K) ≤ K := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx

private def traceTo (K : Compacts X) : kc (preimage hp K) ⟶ kc K :=
  compactStageTrace P (preimage hp K) ≫ compactSupportCochainMap Q (image_preimage_le hp K)

private theorem traceTo_inclusion (K : Compacts X) :
    traceTo P hp K ≫ inc K = inc (preimage hp K) ≫ trace P := by
  rw [traceTo, Category.assoc, compactSupportCochainMap_inclusion, compactStageTrace_inclusion]

private theorem traceTo_stage (K : Compacts X) :
    traceTo P hp K ≫ compactSupportCochainι Q X K =
      compactSupportCochainι Q E (preimage hp K) ≫ compactTrace P := by
  rw [traceTo, Category.assoc, compactSupportCochainMap_ι, compactTrace_stage]

private theorem traceTo_inclusion_apply (K : Compacts X) (r : ℕ) (a : (kc (preimage hp K)).X r) :
    (inc K).f r ((traceTo P hp K).f r a) = traceDegree P r ((inc (preimage hp K)).f r a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (traceTo_inclusion P hp K) r) a

private theorem pullback_inclusion_apply (K : Compacts X) (r : ℕ) (b : (kc K).X r) :
    (inc (preimage hp K)).f r ((compactSupportProperStagePullback Q p hp K).f r b) =
      (Functor.singularPullback Q p).f r ((inc K).f r b) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (compactSupportProperStagePullback_inclusion Q p hp K) r) b

private theorem traceTo_pullback_cup (K : Compacts X) (r s : ℕ) (b : (kc K).X r)
    (a : (cochains E).X s) :
    (traceTo P hp K).f (r+s) (cup (preimage hp K) r s ((compactSupportProperStagePullback Q p hp K).f r b) a) =
      cup K r s b (traceDegree P s a) := by
  apply relativeCochainInclusion_injective Q X (K : Set X)ᶜ (r+s)
  change (inc K).f (r+s) _ = (inc K).f (r+s) _
  rw [traceTo_inclusion_apply, relativeAbsoluteCupWith_inclusion, relativeAbsoluteCupWith_inclusion,
    pullback_inclusion_apply]
  exact traceDegree_pullback_cup P r s ((inc K).f r b) a

private theorem traceTo_homology_pullback_cup (K : Compacts X) (r s : ℕ)
    (b : (kc K).homology r) (a : (cochains E).homology s) :
    HomologicalComplex.homologyMap (traceTo P hp K) (r+s)
        (relativeAbsoluteCohomologyCup (R := ℚ) E (preimage hp K : Set E)ᶜ r s
          (compactSupportProperStageCohomologyPullback Q p hp K r b) a) =
      relativeAbsoluteCohomologyCup (R := ℚ) X (K : Set X)ᶜ r s b
        (HomologicalComplex.homologyMap (trace P) s a) := by
  obtain ⟨a, rfl⟩ := cochainClass_surjective (cochains E) s a
  obtain ⟨b, rfl⟩ := cochainClass_surjective (kc K) r b
  simp only [compactSupportProperStageCohomologyPullback, cochainClass_naturality,
    relativeAbsoluteCohomologyCup_class_class]
  congr 1
  apply Subtype.ext
  exact traceTo_pullback_cup P hp K r s b.val a.val

private theorem traceTo_stage_homology (K : Compacts X) (n : ℕ) :
    HomologicalComplex.homologyMap (traceTo P hp K) n ≫ compactSupportCohomologyι Q X K n =
      compactSupportCohomologyι Q E (preimage hp K) n ≫ HomologicalComplex.homologyMap (compactTrace P) n := by
  change _ ≫ HomologicalComplex.homologyMap (compactSupportCochainι Q X K) n =
    HomologicalComplex.homologyMap (compactSupportCochainι Q E (preimage hp K)) n ≫ _
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, traceTo_stage]

/-- A compactly supported test class pulls back properly, and its product with
an ordinary class commutes with the finite-cover trace on actual cohomology. -/
theorem compactTrace_properPullbackCup (r s : ℕ) (a : (cochains E).homology s)
    (b : compactSupportedCohomology Q X r) :
    HomologicalComplex.homologyMap (compactTrace P) (r+s)
        (compactCohomologyRightCup E r s a (compactSupportedCohomologyProperPullback Q p hp r b)) =
      compactCohomologyRightCup X r s (HomologicalComplex.homologyMap (trace P) s a) b := by
  obtain ⟨K, b, rfl⟩ := compactSupportedCohomology_exists_stage Q X r b
  have hpb := ConcreteCategory.congr_hom (compactSupportCohomologyι_properPullback Q p hp K r) b
  have ht := ConcreteCategory.congr_hom (traceTo_stage_homology P hp K (r+s))
    (relativeAbsoluteCohomologyCup (R := ℚ) E (preimage hp K : Set E)ᶜ r s
      (compactSupportProperStageCohomologyPullback Q p hp K r b) a)
  simp only [ConcreteCategory.comp_apply] at hpb ht
  rw [hpb, compactCohomologyRightCup_stage, compactCohomologyRightCup_stage, ← ht,
    traceTo_homology_pullback_cup]

#print axioms compactTrace_properPullbackCup

end

end MumfordUpstream.FiniteCoverRelativeProjection
