import OAI.Algebra.Homology.CoconeShortExactNaturality
import OAI.Algebra.Homology.MappingConeQuasiIso
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenKernel
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicTopology.DeRham.Comparison.Euclidean
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! The de Rham comparison on a Euclidean open and a chosen open complement.
Both cone maps use the actual restriction and integration cochains. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.Algebra.Homology.MappingConeQuasiIso.CochainComplex.mappingCone
open OAI.Algebra.Homology.CoconeShortExactNaturality.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev C := ModuleCat.{0} ℂ
private abbrev coeff := ModuleCat.of ℂ ℂ
private abbrev extend := ComplexShape.embeddingUpNat.extendFunctor C

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev formRestriction (U O : Opens E) :=
  OpenDeRham.openManifoldDeRhamRestrict E (inf_le_left : U ⊓ O ≤ U)

private abbrev smoothRestriction (U O : Opens E) :=
  ManifoldSmoothPresheaf.manifoldSmoothOpenRestriction E E coeff
    (homOfLE (inf_le_left : U ⊓ O ≤ U))

private abbrev singularRestriction (U O : Opens E) :=
  RelativeOpenSupport.openSupportCochainRestriction (TopCat.of E) coeff O U

/-- The actual de Rham cone of restriction from the open set to
its intersection with the complement, placed one degree lower. -/
def deRhamCone (U O : Opens E) := CochainComplex.mappingCone (extend.map (formRestriction U O))

/-- The restriction cone formed with the actual smooth singular simplices. -/
def smoothCone (U O : Opens E) := CochainComplex.mappingCone (extend.map (smoothRestriction U O))

/-- The restriction cone formed with the native continuous singular simplices. -/
def singularCone (U O : Opens E) := CochainComplex.mappingCone (extend.map (singularRestriction U O))

/-- Genuine integration induces the indicated morphism of restriction cones. -/
def integrate (U O : Opens E) : deRhamCone U O ⟶ smoothCone U O :=
  CochainComplex.mappingCone.map _ _
    (extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E U))
    (extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E (U ⊓ O))) (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun f => extend.map f)
        (ManifoldOpenIntegration.manifoldOpenIntegration_restrict E (M := E)
          (inf_le_left : U ⊓ O ≤ U)))

/-- Restriction to smooth simplices induces the genuine second cone map. -/
def restrictToSmooth (U O : Opens E) : singularCone U O ⟶ smoothCone U O :=
  CochainComplex.mappingCone.map _ _
    (extend.map (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff U))
    (extend.map (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff ↥(U ⊓ O))) (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun f => extend.map f)
        ((ManifoldSmoothPresheaf.manifoldSmoothRestrictionNatTrans E E coeff).naturality
          (homOfLE (inf_le_left : U ⊓ O ≤ U)).op))

private theorem extend_quasiIso {S T : CochainComplex C ℕ} (f : S ⟶ T)
    (h : QuasiIso f) : QuasiIso (extend.map f) :=
  (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr h

theorem integrate_quasiIso [FiniteDimensional ℝ E] (U O : Opens E) :
    QuasiIso (integrate U O) := by
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  let : QuasiIso (extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E U)) :=
    extend_quasiIso _ (Euclidean.manifoldOpenIntegration_quasiIso_euclideanOpen E U)
  let : QuasiIso (extend.map (ManifoldOpenIntegration.manifoldOpenIntegration E (U ⊓ O))) :=
    extend_quasiIso _ (Euclidean.manifoldOpenIntegration_quasiIso_euclideanOpen E (U ⊓ O))
  exact map_quasiIso_of_vertical_quasiIso _ _ _ _ _

theorem restrictToSmooth_quasiIso [FiniteDimensional ℝ E] (U O : Opens E) :
    QuasiIso (restrictToSmooth U O) := by
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  let : QuasiIso (extend.map (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff U)) :=
    extend_quasiIso _ (GlobalSmoothComparison.quasiIso_openManifoldSmoothCochainRestriction E U)
  let : QuasiIso (extend.map (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff ↥(U ⊓ O))) :=
    extend_quasiIso _ (GlobalSmoothComparison.quasiIso_openManifoldSmoothCochainRestriction E (U ⊓ O))
  exact map_quasiIso_of_vertical_quasiIso _ _ _ _ _

/-- The actual open-pair relative cochain sequence, extended by zero to
negative degrees. Its third term uses the literal intersection open. -/
def nativeTopologicalRelativeSequence {X : TopCat.{0}} (U O : Opens X) :=
  (extend.mapShortComplex).obj (RelativeOpenKernel.relativeOpenCochainSequence X coeff O U)

abbrev nativeRelativeSequence (U O : Opens E) :=
  nativeTopologicalRelativeSequence (X := TopCat.of E) U O

private def extendedSequenceEvalIso (S : ShortComplex (CochainComplex C ℕ)) (n : ℕ) :
    ((extend.mapShortComplex).obj S).map (HomologicalComplex.eval C (.up ℤ) (n : ℤ)) ≅
      S.map (HomologicalComplex.eval C (.up ℕ) n) := by
  have h : ComplexShape.embeddingUpNat.f n = (n : ℤ) := rfl
  refine ShortComplex.isoMk (S.X₁.extendXIso _ h) (S.X₂.extendXIso _ h)
    (S.X₃.extendXIso _ h) ?_ ?_
  · change (S.X₁.extendXIso _ h).hom ≫ S.f.f n =
      (HomologicalComplex.extendMap S.f _).f (n : ℤ) ≫ (S.X₂.extendXIso _ h).hom
    rw [HomologicalComplex.extendMap_f _ _ h]
    simp
  · change (S.X₂.extendXIso _ h).hom ≫ S.g.f n =
      (HomologicalComplex.extendMap S.g _).f (n : ℤ) ≫ (S.X₃.extendXIso _ h).hom
    rw [HomologicalComplex.extendMap_f _ _ h]
    simp

private theorem extendedSequence_shortExact (S : ShortComplex (CochainComplex C ℕ))
    (hS : S.ShortExact) : ((extend.mapShortComplex).obj S).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro z
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    exact ShortComplex.shortExact_of_iso (extendedSequenceEvalIso S z).symm
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS z)
  · have hi (n : ℕ) : ComplexShape.embeddingUpNat.f n ≠ z := by
      intro hn
      exact hz (hn ▸ Int.natCast_nonneg n)
    let T := ((extend.mapShortComplex).obj S).map (HomologicalComplex.eval C (.up ℤ) z)
    have h₁ : IsZero T.X₁ := S.X₁.isZero_extend_X ComplexShape.embeddingUpNat z hi
    have h₂ : IsZero T.X₂ := S.X₂.isZero_extend_X ComplexShape.embeddingUpNat z hi
    have h₃ : IsZero T.X₃ := S.X₃.isZero_extend_X ComplexShape.embeddingUpNat z hi
    exact ShortComplex.Splitting.shortExact
      { r := 0
        s := 0
        f_r := h₁.eq_of_src _ _
        s_g := h₃.eq_of_tgt _ _
        id := h₂.eq_of_src _ _ }

theorem nativeTopologicalRelativeSequence_shortExact {X : TopCat.{0}} (U O : Opens X) :
    (nativeTopologicalRelativeSequence U O).ShortExact :=
  extendedSequence_shortExact _ (RelativeOpenKernel.relativeOpenCochainSequence_shortExact
    X coeff O U)

omit [NormedSpace ℝ E] in
theorem nativeRelativeSequence_shortExact (U O : Opens E) :
    (nativeRelativeSequence U O).ShortExact :=
  nativeTopologicalRelativeSequence_shortExact (X := TopCat.of E) U O

/-- The comparison uses the original relative cochain sequence with
the closed complement as support. -/
def singularConeRelativeIso (U O : Opens E) (n : ℕ) :
    (singularCone U O).homology ((n : ℤ) - 1) ≅
      RelativeSequence.relativeSingularCohomology coeff (TopCat.of U)
        (RelativeOpenSupport.relativeOpenSubspace (X := TopCat.of E) (O : Set E) U) n :=
  (shortExactHomologyIsoCone (nativeRelativeSequence U O) (nativeRelativeSequence_shortExact U O)
      ((n : ℤ) - 1) n (by omega)).symm ≪≫
    (RelativeSequence.relativeSingularCochains coeff (TopCat.of U)
      (RelativeOpenSupport.relativeOpenSubspace (X := TopCat.of E) (O : Set E) U)).extendHomologyIso
        ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl

/-- On a regular Euclidean chart, relative de Rham and Betti cohomology
are compared by the actual integration and relative restriction maps. -/
def relativeDeRhamBettiIso [FiniteDimensional ℝ E] (U O : Opens E) (n : ℕ) :
    (deRhamCone U O).homology ((n : ℤ) - 1) ≅
      RelativeSequence.relativeSingularCohomology coeff (TopCat.of U)
        (RelativeOpenSupport.relativeOpenSubspace (X := TopCat.of E) (O : Set E) U) n := by
  let : QuasiIso (integrate U O) := integrate_quasiIso U O
  let : QuasiIso (restrictToSmooth U O) := restrictToSmooth_quasiIso U O
  exact isoOfQuasiIsoAt (integrate U O) _ ≪≫
    (isoOfQuasiIsoAt (restrictToSmooth U O) _).symm ≪≫ singularConeRelativeIso U O n

#print axioms integrate_quasiIso
#print axioms restrictToSmooth_quasiIso
#print axioms relativeDeRhamBettiIso

end
end MumfordUpstream.RelativeOpenDeRhamCone
