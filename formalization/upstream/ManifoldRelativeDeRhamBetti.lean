import MumfordUpstream.ManifoldSupportedDeRhamComparison

/-! Sectionwise relative comparison of the supported de Rham
presheaf with ordinary relative singular cohomology. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Algebra.Homology.CoconeShortExactNaturality.CochainComplex.mappingCocone
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private abbrev Coeff := ModuleCat.of ℂ ℂ

private def nativeSingularConeBettiIso {X : TopCat.{0}} (U O : Opens X) (n : ℕ) :
    ((openPairConePresheaf ((Opens.toTopCat X).op ⋙ Functor.singularCochainsFunctor Coeff) O).obj
      (op U)).homology ((n : ℤ)-1) ≅
      RelativeSequence.relativeSingularCohomology Coeff (TopCat.of U)
        (RelativeOpenSupport.relativeOpenSubspace (X := X) (O : Set X) U) n :=
  (shortExactHomologyIsoCone (nativeTopologicalRelativeSequence (X := X) U O)
      (nativeTopologicalRelativeSequence_shortExact U O) ((n : ℤ)-1) n (by omega)).symm ≪≫
    (RelativeSequence.relativeSingularCochains Coeff (TopCat.of U)
      (RelativeOpenSupport.relativeOpenSubspace (X := X) (O : Set X) U)).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    [SecondCountableTopology M]

/-- For the genuine restriction pair on any manifold open, degree
(n-1) of its de Rham cone gives degree (n) of actual relative
singular cohomology. -/
def manifoldRelativeDeRhamBettiIso (U O : Opens M) (n : ℕ) :
    ((manifoldDeRhamConePresheaf E M O).obj (op U)).homology ((n : ℤ)-1) ≅
      RelativeSequence.relativeSingularCohomology Coeff (TopCat.of U)
        (RelativeOpenSupport.relativeOpenSubspace (X := TopCat.of M) (O : Set M) U) n := by
  let j := (manifoldIntegratePresheaf E M O).app (op U)
  let k := (manifoldRestrictToSmoothPresheaf E M O).app (op U)
  let : QuasiIso j := manifoldIntegratePresheaf_app_quasiIso E M U O
  let : QuasiIso k := manifoldRestrictToSmoothPresheaf_app_quasiIso E M U O
  exact isoOfQuasiIsoAt j _ ≪≫ (isoOfQuasiIsoAt k _).symm ≪≫
    nativeSingularConeBettiIso (X := TopCat.of M) U O n

#print axioms manifoldRelativeDeRhamBettiIso

open RelativeSequence RelativeOpenSupport

/-- The actual contravariant relative comparison under a
homeomorphism carrying the excluded subspace by inverse image. -/
def relativeBettiHomeomorphIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (B : Set Y) (n : ℕ) :
    relativeSingularCohomology Coeff (TopCat.of X) (e ⁻¹' B) n ≅
      relativeSingularCohomology Coeff (TopCat.of Y) B n := by
  let E : TopCat.of X ≅ TopCat.of Y := TopCat.isoOfHomeo e
  let he : Set.MapsTo E.hom (e ⁻¹' B) B := fun _ hx => hx
  let he' : Set.MapsTo E.inv B (e ⁻¹' B) := fun x hx => by
    change e (e.symm x) ∈ B
    simpa only [e.apply_symm_apply] using hx
  refine ⟨relativeSingularCohomologyMap Coeff E.inv he' n,
    relativeSingularCohomologyMap Coeff E.hom he n, ?_, ?_⟩
  · change HomologicalComplex.homologyMap (relativeSingularCochainsMap Coeff E.inv he') n ≫
      HomologicalComplex.homologyMap (relativeSingularCochainsMap Coeff E.hom he) n = _
    rw [← HomologicalComplex.homologyMap_comp,
      relativeSingularCochainsMap_comp_eq_id Coeff E.hom E.inv he he' E.hom_inv_id,
      HomologicalComplex.homologyMap_id]
  · change HomologicalComplex.homologyMap (relativeSingularCochainsMap Coeff E.hom he) n ≫
      HomologicalComplex.homologyMap (relativeSingularCochainsMap Coeff E.inv he') n = _
    rw [← HomologicalComplex.homologyMap_comp,
      relativeSingularCochainsMap_comp_eq_id Coeff E.inv E.hom he' he E.inv_hom_id,
      HomologicalComplex.homologyMap_id]

private def manifoldTopOpenHomeomorph (M : Type) [TopologicalSpace M] :
    ↥(⊤ : Opens M) ≃ₜ M where
  toFun := Subtype.val
  invFun x := ⟨x,trivial⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The support cone at the whole manifold uses its own actual
relative cohomology, with the complementary open as removed subset. -/
def manifoldGlobalRelativeDeRhamBettiIso (O : Opens M) (n : ℕ) :
    ((manifoldDeRhamConePresheaf E M O).obj (op ⊤)).homology ((n : ℤ)-1) ≅
      relativeSingularCohomology Coeff (TopCat.of M) (O : Set M) n :=
  manifoldRelativeDeRhamBettiIso E M ⊤ O n ≪≫
    relativeBettiHomeomorphIso (manifoldTopOpenHomeomorph M) (O : Set M) n

#print axioms manifoldGlobalRelativeDeRhamBettiIso

end
end MumfordUpstream.RelativeOpenDeRhamCone
