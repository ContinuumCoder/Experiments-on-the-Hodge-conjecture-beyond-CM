import MumfordUpstream.CubicRelativeDivisorSign
import MumfordUpstream.CubicCertifiedModificationSign
import MumfordUpstream.StrictTransformInvolution
import MumfordUpstream.CubicRelativeStrictCenterSmooth

/-! The covering involution acts on the actual proper relative strict family over its parameter scheme. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000

local notation "R" => CertifiedFrameRing

variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (A : CubicCoefficients R) (Z : RelativeClosedCubic A)

local instance : IsNoetherianRing R := by
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev S := strictTransformScheme (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev j := strictTransformInclusion (M D hD).toBase Z.inclusion (M D hD).outside
private abbrev f := relativeCubicStrictStructure certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD A Z

theorem exists_certifiedStrictInvolution :
    ∃ s : S D hD A Z ⟶ S D hD A Z,
      s ≫ s = 𝟙 _ ∧ s ≫ f D hD A Z = f D hD A Z ∧
      s ≫ j D hD A Z = j D hD A Z ≫ (certifiedModificationInvolution D hD).global := by
  let L := certifiedModificationInvolution D hD
  obtain ⟨c,hc⟩ := exists_relativeClosedCubic_sign A Z
  have hc' : c ≫ Z.inclusion = Z.inclusion ≫ L.base := hc
  obtain ⟨s,hs,hSquare⟩ := exists_strictTransform_involution (M D hD) L Z.inclusion c hc'
  refine ⟨s,hSquare,?_,hs⟩
  change s ≫ j D hD A Z ≫ (M D hD).toBase ≫ cubicRelativeAmbientProjection R =
    j D hD A Z ≫ (M D hD).toBase ≫ cubicRelativeAmbientProjection R
  rw [← Category.assoc s,hs,Category.assoc,← Category.assoc L.global,L.global_over,
    Category.assoc]
  exact congrArg (fun g => j D hD A Z ≫ (M D hD).toBase ≫ g) (cubicRelativeAmbientSign_over R)

#print axioms exists_certifiedStrictInvolution

end
end MumfordUpstream.CubicAmbientTopology
