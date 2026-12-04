import MumfordUpstream.OpenModificationComparison
import MumfordUpstream.GlobalBlowupAffineChartComparison
import MumfordUpstream.CubicWitnessCommonReducedBoundary
import MumfordUpstream.CubicAmbientIntegral
import OAI.AlgebraicGeometry.Resolution.Blowups.GlobalBlowup.Projectivity
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! The compact modification used for the strict cubic transform is the
global Rees blowup of the actual two finite-order centers. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicFormsModel
open OAI.AlgebraicGeometry.Resolution.Blowups
open GlobalBlowup.Data.Construction
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

local instance : IsLocallyNoetherian cubicAmbientScheme :=
  LocallyOfFiniteType.isLocallyNoetherian cubicAmbientToComplex

include hD in
theorem compactCubicCenterIdeal_ne_bot : compactCubicCenterIdeal h₀ h₁ hA hdet D ≠ ⊥ := by
  let η : Spec (.of NewtonAmbientRing) := ⟨⊥, Ideal.isPrime_bot⟩
  have hOut : witnessFiniteAffineEmbedding η ∉ witnessCompactPoints := by
    rintro ⟨j,hj⟩
    have he : witnessFinitePoint j = η := witnessFiniteAffineEmbedding.isOpenEmbedding.injective hj
    have hX : X (4 : Fin 5) ∈ (witnessFinitePoint j).asIdeal := by
      change eval (actualFramedCenter (witnessRows ℂ) 8 j) (X (4 : Fin 5)) = 0
      rw [eval_X]
      fin_cases j <;> rfl
    rw [he] at hX
    exact X_ne_zero (4 : Fin 5) hX
  intro h
  have hs := compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD
  rw [h, Scheme.IdealSheafData.support_bot] at hs
  exact hOut (hs ▸ Set.mem_univ (witnessFiniteAffineEmbedding η))

/-- The comparison is over the original compact ambient scheme and preserves
both the local blowup and the complement of the two centers. -/
theorem exists_witnessCompactModification_iso_globalBlowup :
    ∃ e : (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel ≅
        globalBlowup (compactCubicCenterIdeal h₀ h₁ hA hdet D)
          (compactCubicCenterIdeal_ne_bot h₀ h₁ hA hdet D hD),
      e.hom ≫ globalBlowupToBase (compactCubicCenterIdeal h₀ h₁ hA hdet D)
          (compactCubicCenterIdeal_ne_bot h₀ h₁ hA hdet D hD) =
        (witnessCompactModification h₀ h₁ hA hdet D hD).toBase := by
  let M := witnessCompactModification h₀ h₁ hA hdet D hD
  let I := compactCubicCenterIdeal h₀ h₁ hA hdet D
  let hI := compactCubicCenterIdeal_ne_bot h₀ h₁ hA hdet D hD
  let g := globalBlowupToBase I hI
  obtain ⟨a,ha⟩ := globalBlowup_specChart_of_comap_ker witnessFiniteAffineEmbedding I hI
    (witnessAffineCenterUnion h₀ h₁ hA hdet D) (compactCenterIdeal_affine_comap h₀ h₁ hA hdet D hD)
  have hU : M.outside = I.support.compl := by
    ext x
    change x ∉ witnessCompactPoints ↔ x ∉ (I.support : Set cubicAmbientScheme)
    rw [compactCubicCenterIdeal_support h₀ h₁ hA hdet D hD]
  let : IsIso (g ∣_ M.outside) := hU.symm ▸ Blowup.Complement.Construction.globalBlowup_supportComplement_isIso I hI
  let e : (g ⁻¹ᵁ M.outside).toScheme ≅ M.outside.toScheme := asIso (g ∣_ M.outside)
  let b : M.outside.toScheme ⟶ globalBlowup I hI := e.inv ≫ (g ⁻¹ᵁ M.outside).ι
  let : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (e.inv ≫ (g ⁻¹ᵁ M.outside).ι))
  have hb : IsPullback b (𝟙 M.outside.toScheme) g M.outside.ι := by
    apply (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
    · rw [Category.id_comp]
      change (e.inv ≫ (g ⁻¹ᵁ M.outside).ι) ≫ g = _
      rw [Category.assoc, ← morphismRestrict_ι]
      exact e.inv_hom_id_assoc _
    · change g ⁻¹ᵁ M.outside.ι.opensRange = (e.inv ≫ (g ⁻¹ᵁ M.outside).ι).opensRange
      rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
  exact M.exists_iso_of_cartesian_charts g a b ha hb

/-- A projective presentation of the compact ambient yields a projective
presentation of the very same modification used for the cubic. -/
theorem witnessCompactModification_projective
    (P : ProjectivePresentation cubicAmbientScheme cubicAmbientToComplex) :
    Nonempty (ProjectivePresentation (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel
      ((witnessCompactModification h₀ h₁ hA hdet D hD).toBase ≫ cubicAmbientToComplex)) := by
  obtain ⟨e, he⟩ := exists_witnessCompactModification_iso_globalBlowup h₀ h₁ hA hdet D hD
  let Q := GlobalBlowup.Projectivity.Construction.globalBlowupProjectivePresentation P
    (compactCubicCenterIdeal h₀ h₁ hA hdet D) (compactCubicCenterIdeal_ne_bot h₀ h₁ hA hdet D hD)
  refine ⟨⟨Q.ambientDimension, e.hom ≫ Q.embedding, inferInstance, ?_⟩⟩
  rw [Category.assoc, Q.over_base, ← Category.assoc, he]

#print axioms exists_witnessCompactModification_iso_globalBlowup
#print axioms witnessCompactModification_projective

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
