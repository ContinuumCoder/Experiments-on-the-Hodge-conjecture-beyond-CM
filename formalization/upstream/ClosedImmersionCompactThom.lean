import OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.CompactStageNaturality
import OAI.AlgebraicTopology.Duality.Poincare.CapRelativeTrace

/-! The complex Thom map obtained from the least removed open
is compatible with forgetting any specified compact support. -/

namespace MumfordUpstream.ClosedImmersionCompactThom

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Thom.Closed.ComplexImmersion.Constructions
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.SourceSheaf.Constructions.Construction
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.SupportedThomSource.Constructions.Construction
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.SupportedSourceNaturality.Constructions.Construction
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.CompactStageNaturality.Constructions.Construction
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.GlobalSourceNaturality.Constructions.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.OpenEmbeddingExtension.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.RelativeTopSupportNaturality.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Duality.Poincare.CapRelativeTrace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (A : Set X) (n : ℕ) := relativeSingularCohomology Q X A n
private abbrev changeSupport (X : TopCat.{0}) {A B : Set X} (h : A ⊆ B) (n : ℕ) :=
  HomologicalComplex.homologyMap (relativeComplementChange X h) n

private theorem changeSupport_empty_forget (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    changeSupport X (Set.empty_subset A) n ≫ (relativeEmptyCohomologyIso Q X n).hom =
      relativeCohomologyInclusion Q X A n := by
  rw [relativeEmptyCohomologyIso_hom]
  change HomologicalComplex.homologyMap (relativeComplementChange X (Set.empty_subset A)) n ≫
    HomologicalComplex.homologyMap (relativeCochainInclusion Q X ∅) n = _
  rw [← HomologicalComplex.homologyMap_comp]
  unfold relativeComplementChange
  rw [relativeCochainInclusion_naturality, Functor.singularPullback_id, Category.comp_id]

variable {V : ComplexManifold} {p : ℕ} (Z : ClosedComplexImmersion V p)

private abbrev B := Z.regularThomComplementOpen
private abbrev X := TopCat.of Z.regularAnalyticSpace
private abbrev Y := TopCat.of Z.regularAmbientSpace
private abbrev i := regularSourceInclusionMap V Z
private abbrev sourceComplement (O : Opens (Y Z)) : Set (X Z) := (Opens.map (i Z)).obj O
private abbrev targetComplement (O : Opens (Y Z)) : Set (Y Z) := B Z ⊔ O
private abbrev compactImage (K : Compacts (X Z)) : Compacts (Y Z) := embeddingCompactImage (i Z) K

variable (a : cochainCocycles (relativeSingularCochains Q (Y Z) (B Z : Set (Y Z))) (2*p))
  (ha : cochainClass _ (2*p) a = Z.regularThomClass)

private def sourceEmpty (n : ℕ) : H (X Z) (sourceComplement Z ⊥) n ≅ H (X Z) ∅ n :=
  eqToIso (congrArg (fun S => H (X Z) S n) (by ext x; rfl))

private def targetOrdinary (n : ℕ) :
    H (Y Z) (targetComplement Z ⊥) (2*p+n) ≅ H (Y Z) (B Z : Set (Y Z)) (2*p+n) :=
  eqToIso (congrArg (fun S => H (Y Z) S (2*p+n)) (by simp))

/-- The absolute source version of the ordinary Thom map, at the empty
removed subset of the source and the actual divisor complement in the ambient. -/
def closedImmersionCompactThomIso (n : ℕ) :
    Basic.singularCohomology Q (X Z) n ≅ H (Y Z) (B Z : Set (Y Z)) (2*p+n) :=
  (relativeEmptyCohomologyIso Q (X Z) n).symm ≪≫ (sourceEmpty Z n).symm ≪≫
    regularSourceThomSupportedGlobalIso Z a ha ⊥ n ≪≫ targetOrdinary Z n

/-- The genuine closed-immersion Thom comparison at each compact stage
induces the same map after forgetting the prescribed compact support. -/
theorem closedImmersionCompactThomIso_stage (K : Compacts (X Z)) (n : ℕ) :
    relativeCohomologyInclusion Q (X Z) (K : Set (X Z))ᶜ n ≫
      (closedImmersionCompactThomIso Z a ha n).hom =
    (regularSourceCompactThomStageIso Z a ha K n).hom ≫
      changeSupport (Y Z) (regularThomComplement_le_compactComplement Z K) (2*p+n) := by
  let O := regularCompactImageComplement Z K
  let h : (⊥ : Opens (Y Z)) ≤ O := bot_le
  let hs : sourceComplement Z ⊥ ⊆ sourceComplement Z O := fun _ hx => h hx
  let ht : targetComplement Z ⊥ ⊆ targetComplement Z O := sup_le_sup_left h (B Z)
  let hs' : (∅ : Set (X Z)) ⊆ (K : Set (X Z))ᶜ := Set.empty_subset _
  let ht' : (B Z : Set (Y Z)) ⊆ (compactImage Z K : Set (Y Z))ᶜ :=
    regularThomComplement_le_compactComplement Z K
  let e : sourceComplement Z ⊥ = ∅ := by ext x; rfl
  let d : targetComplement Z ⊥ = (B Z : Set (Y Z)) := by simp
  have hn := sourceTargetIso_naturality
    (eqToIso (congrArg (fun S => H (X Z) S n) (regularCompactImageComplement_preimage Z K)))
    (sourceEmpty Z n)
    (regularSourceThomSupportedGlobalIso Z a ha O n)
    (regularSourceThomSupportedGlobalIso Z a ha ⊥ n)
    (eqToIso (congrArg (fun S => H (Y Z) S (2*p+n)) (regularCompactThom_unionComplement Z K)))
    (targetOrdinary Z n)
    (changeSupport (X Z) hs' n) (changeSupport (X Z) hs n)
    (changeSupport (Y Z) ht (2*p+n)) (changeSupport (Y Z) ht' (2*p+n))
    (relativeComplementChange_cast_naturality (X Z) hs hs' e
      (regularCompactImageComplement_preimage Z K) n)
    (regularSourceThomSupportedGlobalIso_support_naturality Z a ha h n)
    (relativeComplementChange_cast_naturality (Y Z) ht ht' d
      (regularCompactThom_unionComplement Z K) (2*p+n))
  rw [← changeSupport_empty_forget]
  simpa only [closedImmersionCompactThomIso, regularSourceCompactThomStageIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc] using hn

#print axioms closedImmersionCompactThomIso_stage

end
end MumfordUpstream.ClosedImmersionCompactThom
