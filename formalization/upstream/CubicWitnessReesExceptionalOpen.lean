import MumfordUpstream.CubicWitnessProperModification
import OAI.AlgebraicGeometry.Resolution.Blowups.ExceptionalIdeal

/-! The complement of the two actual centers restricts to a principal
open on every affine Rees chart of the proper witness modification. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups
open Blowup.Charts.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev J := witnessAffineCenterUnion h₀ h₁ hA hdet D
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD

variable (a : J h₀ h₁ hA hdet D)

abbrev witnessReesChartRing := blowupChart (J h₀ h₁ hA hdet D) a

abbrev witnessReesChartConstants : NewtonAmbientRing →+* witnessReesChartRing h₀ h₁ hA hdet D a :=
  blowupChartConstants (J h₀ h₁ hA hdet D) a

def witnessReesExceptionalParameter : witnessReesChartRing h₀ h₁ hA hdet D a :=
  witnessReesChartConstants h₀ h₁ hA hdet D a a.val

def witnessReesLocalChart : Spec (.of (witnessReesChartRing h₀ h₁ hA hdet D a)) ⟶
    (M h₀ h₁ hA hdet D hD).localModel :=
  Proj.awayι (ReesGrading.Construction.reesGrade (J h₀ h₁ hA hdet D))
    (reesGenerator (J h₀ h₁ hA hdet D) a) (reesGenerator_mem (J h₀ h₁ hA hdet D) a) one_pos

instance witnessReesLocalChart_open : IsOpenImmersion (witnessReesLocalChart h₀ h₁ hA hdet D hD a) := by
  unfold witnessReesLocalChart
  infer_instance

def witnessReesCompactChart : Spec (.of (witnessReesChartRing h₀ h₁ hA hdet D a)) ⟶
    (M h₀ h₁ hA hdet D hD).globalModel :=
  witnessReesLocalChart h₀ h₁ hA hdet D hD a ≫ (M h₀ h₁ hA hdet D hD).localInclusion

theorem witnessReesCompactChart_over :
    witnessReesCompactChart h₀ h₁ hA hdet D hD a ≫ (M h₀ h₁ hA hdet D hD).toBase =
      Spec.map (CommRingCat.ofHom (witnessReesChartConstants h₀ h₁ hA hdet D a)) ≫ witnessFiniteAffineEmbedding := by
  let u := witnessReesLocalChart h₀ h₁ hA hdet D hD a
  let m := M h₀ h₁ hA hdet D hD
  change (u ≫ m.localInclusion) ≫ m.toBase = _
  rw [Category.assoc, m.modelInclusion_toBase false]
  change u ≫ m.localMap ≫ witnessFiniteAffineEmbedding = _
  rw [← Category.assoc]
  exact congrArg (· ≫ witnessFiniteAffineEmbedding) (affineBlowup_chart_structureMap _ a)

theorem witnessReesCompactChart_outside :
    (witnessReesCompactChart h₀ h₁ hA hdet D hD a ≫ (M h₀ h₁ hA hdet D hD).toBase) ⁻¹ᵁ
      witnessModelOutside = PrimeSpectrum.basicOpen (witnessReesExceptionalParameter h₀ h₁ hA hdet D a) := by
  rw [witnessReesCompactChart_over, Scheme.Hom.comp_preimage,
    witnessFiniteAffineEmbedding_outside h₀ h₁ hA hdet D hD]
  ext p
  change (¬ (J h₀ h₁ hA hdet D) ≤ p.asIdeal.comap (witnessReesChartConstants h₀ h₁ hA hdet D a)) ↔
    witnessReesExceptionalParameter h₀ h₁ hA hdet D a ∉ p.asIdeal
  rw [← Ideal.map_le_iff_le_comap, ExceptionalIdeal.Construction.blowupChart_extendedIdeal,
    Ideal.span_singleton_le_iff_mem]
  rfl

#print axioms witnessReesCompactChart_outside

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
