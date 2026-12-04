import MumfordUpstream.CubicWitnessCommonReducedBoundary
import MumfordUpstream.CubicWitnessAffineDivisorRing
import MumfordUpstream.CubicAlgebraicAnalyticEquations
import MumfordUpstream.CubicWitnessNeighborhood

/-! The common pointed étale modification identifies the actual
compact cubic's total transform with the corrected Newton polynomial. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicAlgebraicDivisorGlobal CubicCompactAffineChart
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem closedKernel_comap {T Z X Y : Scheme.{0}} {i : Z ⟶ Y}
    [IsClosedImmersion i] {v : T ⟶ X} {u : T ⟶ Z} {f : X ⟶ Y}
    (H : IsPullback v u f i) : i.ker.comap f = v.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i f,
    ← H.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso]

private theorem quotientKernel_comap {R B : Type} [CommRing R] [CommRing B]
    (I : Ideal R) (f : R →+* B) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker.comap (Spec.map (CommRingCat.ofHom f)) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map f)))).ker := by
  let : Algebra R B := f.toAlgebra
  exact Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap (S := B) I

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (j : Fin 2)

/-- The equation in the corrected Newton coordinates at the indicated
singular point of the fixed compact cubic. -/
def witnessCorrectedNewtonEquation : MvPolynomial NewtonVariable ℂ :=
  X NewtonVariable.z ^ 2 + rename branchToNewton
    (branchCorrection (D j) (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j))

abbrev witnessCorrectedNewtonIdeal : Ideal NewtonAmbientRing :=
  Ideal.span {rename variableIndex (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)}

abbrev witnessCorrectedNewtonInclusion :
    Spec (.of (NewtonAmbientRing ⧸ witnessCorrectedNewtonIdeal h₀ h₁ hA hdet D j)) ⟶
      Spec (.of NewtonAmbientRing) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

private abbrev normalizedSpec (d : NewtonAmbientRing) :
    Spec (.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d)) ⟶ Spec (.of NewtonAmbientRing) :=
  Spec.map (CommRingCat.ofHom (witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d))

private theorem affineCubicIdeal_comap :
    (cubicDivisorToAmbient witnessCoefficients).ker.comap witnessFiniteAffineEmbedding =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (witnessFiniteDivisorIdeal witnessCoefficients)))).ker := by
  rw [closedKernel_comap (witnessFiniteAffineDivisorInclusion_isPullback witnessCoefficients)]
  rw [← witnessFiniteDivisorRingIso_inclusion witnessCoefficients, Scheme.Hom.ker_comp_of_isIso]

theorem witnessCommonCubic_ideal_comap_eq (d : NewtonAmbientRing) :
    (cubicDivisorToAmbient witnessCoefficients).ker.comap
      (Spec.map (CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)) ≫ witnessFiniteAffineEmbedding) =
    (witnessCorrectedNewtonInclusion h₀ h₁ hA hdet D j).ker.comap
      (normalizedSpec h₀ h₁ hA hdet D j d) := by
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  let f : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
  let g : NewtonAmbientRing →+* B := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
  let I := witnessFiniteDivisorIdeal witnessCoefficients
  let J := witnessCorrectedNewtonIdeal h₀ h₁ hA hdet D j
  have hIJ : I.map g = J.map f := by
    change (Ideal.span {witnessFiniteAffineEquation witnessCoefficients}).map g = _
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {g (witnessFiniteAffineEquation witnessCoefficients)} =
      (Ideal.span {rename variableIndex (witnessCorrectedNewtonEquation h₀ h₁ hA hdet D j)}).map f
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    change f (newtonCorrection (D j) (witnessFramePolynomialEquiv h₀ h₁ hA hdet j
      (witnessFiniteAffineEquation witnessCoefficients))) = _
    rw [← CubicAmbientTopology.coefficients_at_witness]
    exact congrArg f (witnessCorrectedPolynomial_equation h₀ h₁ hA hdet j (D j))
  rw [Scheme.IdealSheafData.comap_comp, affineCubicIdeal_comap]
  have hG := quotientKernel_comap (R := NewtonAmbientRing) (B := B) I g
  have hF := quotientKernel_comap (R := NewtonAmbientRing) (B := B) J f
  exact hG.trans (by rw [hIJ]; exact hF.symm)

/-- Both modifications carry the very same pulled-back cubic ideal
on the common étale model. -/
theorem witnessCommonCubic_totalTransform_eq (d : NewtonAmbientRing)
    (hD : ∀ j i, (D j i).IsHomogeneous 2) {Y : Scheme}
    (π : Y ⟶ Spec (.of (WitnessCommonCenterRing h₀ h₁ hA hdet D j d)))
    (a : Y ⟶ (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel)
    (b : Y ⟶ witnessNewtonScheme)
    (ha : a ≫ (witnessCompactModification h₀ h₁ hA hdet D hD).toBase =
      π ≫ (Spec.map (CommRingCat.ofHom (witnessOriginalEtaleMap h₀ h₁ hA hdet D j d)) ≫
        witnessFiniteAffineEmbedding))
    (hb : b ≫ witnessNewtonToAmbient =
      π ≫ normalizedSpec h₀ h₁ hA hdet D j d) :
    ((cubicDivisorToAmbient witnessCoefficients).ker.comap
        (witnessCompactModification h₀ h₁ hA hdet D hD).toBase).comap a =
      ((witnessCorrectedNewtonInclusion h₀ h₁ hA hdet D j).ker.comap witnessNewtonToAmbient).comap b := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ha, hb]
  rw [Scheme.IdealSheafData.comap_comp _ π, Scheme.IdealSheafData.comap_comp _ π,
    witnessCommonCubic_ideal_comap_eq h₀ h₁ hA hdet D j d]

#print axioms witnessCommonCubic_ideal_comap_eq
#print axioms witnessCommonCubic_totalTransform_eq

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
