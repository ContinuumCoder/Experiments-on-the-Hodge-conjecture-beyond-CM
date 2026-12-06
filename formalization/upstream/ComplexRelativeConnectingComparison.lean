import OAI.AlgebraicTopology.Cohomology.Singular.SupportedRelativeComparison

/-! The ordinary relative connecting is the connecting of the actual
supported singular-sheaf sections, using the unaltered sheafification maps. -/

namespace MumfordUpstream.ComplexRelativeConnectingComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private abbrev C := ModuleCat.of ℂ ℂ

variable (X : TopCat.{0}) (O U : Opens X)

private abbrev V := RelativeOpenSupport.relativeOpenSubspace (O : Set X) U
private abbrev R := relativeCochainSequence C (TopCat.of U) (V X O U)
private abbrev k := OpenSheafComparison.singularSheafSectionsRestriction C X
  (homOfLE (inf_le_left : U ⊓ O ≤ U))
private abbrev B := SurjectiveQuasiIso.cochainKernelSequence (k X O U)

/-- The raw relative cochain and the actual supported sections use the
same restriction sequence on every actual ambient open. -/
def relativeConnectingSequenceComparison : R X O U ⟶ B X O U where
  τ₁ := (RelativeOpenSupport.relativeOpenSupportKernelIso X C O U).hom ≫
    SupportedRelativeMap.openSupportedSingularKernelComparison C X O U
  τ₂ := OpenSheafComparison.singularCochainsToOpenSheafSections C X U
  τ₃ := (RelativeOpenSupport.relativeOpenIntersectionCochainsIso X C O U).hom ≫
    OpenSheafComparison.singularCochainsToOpenSheafSections C X (U ⊓ O)
  comm₁₂ := by
    change (_ ≫ _) ≫ kernel.ι (k X O U) =
      relativeCochainInclusion C (TopCat.of U) (V X O U) ≫ _
    rw [Category.assoc, SupportedRelativeMap.openSupportedSingularKernelComparison_inclusion,
      ← Category.assoc, RelativeOpenSupport.relativeOpenSupportKernelIso_inclusion]
  comm₂₃ := by
    change _ ≫ k X O U = subspaceCochainRestriction C (TopCat.of U) (V X O U) ≫ _ ≫ _
    rw [← Category.assoc, RelativeOpenSupport.relativeOpenIntersectionCochainsIso_restriction]
    exact (OpenSheafComparison.singularCochainsToOpenSheafSections_naturality C X
      (homOfLE (inf_le_left : U ⊓ O ≤ U))).symm

/-- Comparing to actual supported cochains preserves the boundary,
including the sign of the connecting in ordinary relative cohomology. -/
theorem relativeConnectingToSupported (h : (B X O U).ShortExact) (n : ℕ) :
    let e := relativeConnectingSequenceComparison X O U
    relativeCohomologyConnecting C (TopCat.of U) (V X O U) n ≫ homologyMap e.τ₁ (n+1) =
      homologyMap e.τ₃ n ≫ h.δ n (n+1) rfl :=
  HomologicalComplex.HomologySequence.δ_naturality (relativeConnectingSequenceComparison X O U)
    (relativeCochainSequence_shortExact C (TopCat.of U) (V X O U)) h n (n+1) rfl

theorem relativeConnectingToSupported_of_paracompact
    [ParacompactSpace (U ⊓ O : Opens X)] [T2Space (U ⊓ O : Opens X)] (n : ℕ) :
    let e := relativeConnectingSequenceComparison X O U
    let h := SupportedRelativeComparison.supportedSingularSheafKernelSequence_shortExact C X O U
    relativeCohomologyConnecting C (TopCat.of U) (V X O U) n ≫ homologyMap e.τ₁ (n+1) =
      homologyMap e.τ₃ n ≫ h.δ n (n+1) rfl :=
  relativeConnectingToSupported X O U
    (SupportedRelativeComparison.supportedSingularSheafKernelSequence_shortExact C X O U) n

#print axioms relativeConnectingToSupported
#print axioms relativeConnectingToSupported_of_paracompact

end
end MumfordUpstream.ComplexRelativeConnectingComparison

