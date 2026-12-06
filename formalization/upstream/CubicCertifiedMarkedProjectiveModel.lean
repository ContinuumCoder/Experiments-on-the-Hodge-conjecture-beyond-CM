import MumfordUpstream.CubicRelativeAmbientOutside
import MumfordUpstream.CubicRelativeStrictProjectivity
import MumfordUpstream.CubicCertifiedStrictCenters
import MumfordUpstream.CubicCertifiedParameterIntegral

/-! A single corrected compact family carries both pointed strict charts and the common projective embedding. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "R" => CertifiedFrameRing
private abbrev A := framedCoefficients.map frameToCertified
private abbrev e := certifiedRelativeFrameEquiv
private abbrev p := certifiedRelativeCenter
private abbrev he := certifiedRelativeFrameEquiv_origin

local instance : IsNoetherianRing R := by
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

/-- The corrected strict family and its chosen embedding can be taken
simultaneously over the whole certified parameter ring. -/
theorem exists_certifiedMarkedProjectiveModel (C₀ : RelativeClosedCubic A) :
    ∃ (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2),
      CertifiedStrictBoundaryCharts C₀ D hD ∧
      ∃ (n : ℕ) (j : strictTransformScheme (certifiedRelativeCorrectedModification D hD).toBase C₀.inclusion
          (certifiedRelativeCorrectedModification D hD).outside ⟶
        pullback (projectiveSpaceToBase n) (affineSchemeOver ℂ R).hom),
        IsClosedImmersion j ∧ j ≫ pullback.snd _ _ = relativeCubicStrictStructure e p he D hD A C₀ := by
  let : IsDomain R := certifiedFrameRing_isDomain
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  obtain ⟨D,hD,hC⟩ := exists_certifiedStrictCenter_normalCrossingPair C₀
  have hOut := cubicRelativeCorrectedModification_outside_nonempty e p he D hD
  exact ⟨D,hD,hC,exists_relativeCubicStrict_projectiveEmbedding e p he D hD hOut A C₀⟩

#print axioms exists_certifiedMarkedProjectiveModel

end
end MumfordUpstream.CubicAmbientTopology
