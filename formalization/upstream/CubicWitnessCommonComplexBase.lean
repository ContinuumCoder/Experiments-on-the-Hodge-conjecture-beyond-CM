import MumfordUpstream.CubicWitnessCommonModification
import MumfordUpstream.CubicWitnessFiniteAmbientPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! The two maps in the common pointed étale comparison use
the same structure morphism to the complex base. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicBaseProjection CubicAlgebraicFormsModel
open CubicProjectiveBaseTransition
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.PiExponent.ProjectiveLine (chartMap structureMap chartMap_structureMap)
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem cubicAmbient_structure_eq :
    cubicAmbientToComplex = cubicAmbientProjection ≫ structureMap ℂ := by
  apply witnessAmbientBaseCover.hom_ext
  intro j
  change chartImmersion j ≫ cubicAmbientToComplex = chartImmersion j ≫ cubicAmbientProjection ≫ structureMap ℂ
  have h : chartImmersion j ≫ cubicAmbientToComplex = affineStructure := (affineModelEmbedding j).w
  rw [h, ← Category.assoc, cubicAmbientProjection_chart]
  change affineStructure = (projectiveStructure chartBase ≫ chartMap ℂ (!j)) ≫ structureMap ℂ
  rw [Category.assoc, chartMap_structureMap]
  rfl

theorem witnessFiniteAffineEmbedding_structure :
    witnessFiniteAffineEmbedding ≫ cubicAmbientToComplex =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)) := by
  rw [cubicAmbient_structure_eq, ← witnessFiniteAmbientAffineIso_embedding]
  exact witnessFiniteAmbientOpenOver.w

private theorem Spec_map_comp_scalar {R S : Type} [CommRing R] [CommRing S]
    (f g : R →+* S) (c : ℂ →+* R) (h : f.comp c = g.comp c) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom c) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom c) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (j : Fin 2) (d : NewtonAmbientRing)

private theorem originalEtaleMap_scalar (z : ℂ) :
    witnessOriginalEtaleMap h₀ h₁ hA hdet D j d (algebraMap ℂ NewtonAmbientRing z) =
      witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d (algebraMap ℂ NewtonAmbientRing z) := by
  change witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
      (newtonCorrection (D j) (witnessFramePolynomialEquiv h₀ h₁ hA hdet j
        (algebraMap ℂ NewtonAmbientRing z))) = _
  rw [AlgEquiv.commutes, AlgHom.commutes]

theorem witnessCommonBaseStructure_eq :
    Spec.map (show CommRingCat.of NewtonAmbientRing ⟶
      CommRingCat.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d) from
      CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)) ≫
        witnessFiniteAffineEmbedding ≫ cubicAmbientToComplex =
      Spec.map (show CommRingCat.of NewtonAmbientRing ⟶
        CommRingCat.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d) from
        CommRingCat.ofHom (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)) := by
  rw [witnessFiniteAffineEmbedding_structure]
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  exact Spec_map_comp_scalar (R := NewtonAmbientRing) (S := B) _ _ _
    (RingHom.ext (originalEtaleMap_scalar h₀ h₁ hA hdet D j d))

/-- A complex point at one of the two centers is the actual evaluation
morphism at the prescribed affine coordinates. -/
theorem witnessCompactCenter_specPoint_eq
    (q : Spec (.of ℂ) ⟶ cubicAmbientScheme)
    (hq : q ≫ cubicAmbientToComplex = 𝟙 _)
    (hqj : q (IsLocalRing.closedPoint ℂ) = witnessFiniteAffineEmbedding (witnessFinitePoint j)) :
    q = Spec.map (CommRingCat.ofHom (eval (actualFramedCenter (witnessRows ℂ) 8 j))) ≫
      witnessFiniteAffineEmbedding := by
  let e := (eval (actualFramedCenter (witnessRows ℂ) 8 j))
  let s := Spec.map (CommRingCat.ofHom e) ≫ witnessFiniteAffineEmbedding
  have hs : s ≫ cubicAmbientToComplex = 𝟙 _ := by
    change (Spec.map (CommRingCat.ofHom e) ≫ witnessFiniteAffineEmbedding) ≫ cubicAmbientToComplex = _
    rw [Category.assoc, witnessFiniteAffineEmbedding_structure, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact eval_C
  apply ext_of_apply_closedPoint_eq cubicAmbientToComplex hq hs
  rw [hqj]
  change witnessFiniteAffineEmbedding (witnessFinitePoint j) =
    witnessFiniteAffineEmbedding ((Spec.map (CommRingCat.ofHom e)) (IsLocalRing.closedPoint ℂ))
  apply congrArg witnessFiniteAffineEmbedding
  apply PrimeSpectrum.ext
  change RingHom.ker e = Ideal.comap e (IsLocalRing.maximalIdeal ℂ)
  rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]

#print axioms witnessFiniteAffineEmbedding_structure
#print axioms witnessCommonBaseStructure_eq
#print axioms witnessCompactCenter_specPoint_eq

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
