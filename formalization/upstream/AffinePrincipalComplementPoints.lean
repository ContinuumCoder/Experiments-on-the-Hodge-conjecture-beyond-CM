import MumfordUpstream.AffinePrincipalComplexPoints
import OAI.AlgebraicGeometry.Comparison.Betti.ClosedImmersion.PointRange
import OAI.AlgebraicGeometry.Comparison.Betti.Open.AffineIsoEvaluation
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! The actual principal open on a smooth affine complex scheme has the
native analytic complement of the same divisor equation as its image. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable (A : Type) [CommRing A] [Algebra ℂ A] (g : A)

private abbrev X := AffineComplexPoints.affineSchemeOver ℂ A

abbrev affinePrincipalComplementOpen : (X A).left.Opens := PrimeSpectrum.basicOpen g
abbrev affinePrincipalComplementOver := Open.AffineIsoEvaluation.openOver (X A) (affinePrincipalComplementOpen A g)
abbrev affinePrincipalComplementInclusion : affinePrincipalComplementOver A g ⟶ X A :=
  Open.AffineIsoEvaluation.openInclusion (X A) (affinePrincipalComplementOpen A g)

theorem affinePrincipalDivisor_scheme_range :
    Set.range (affinePrincipalDivisorMap A g).left = PrimeSpectrum.zeroLocus {g} := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {g}))) = _
  rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,
    PrimeSpectrum.zeroLocus_span]

theorem affinePrincipalComplement_divisor_disjoint
    (x : (AffineComplexPoints.affineSchemeOver ℂ (Mumford.Cubic.hypersurfaceRing g)).left) :
    (affinePrincipalDivisorMap A g).left x ∉ (affinePrincipalComplementInclusion A g).left.opensRange := by
  have hx : (affinePrincipalDivisorMap A g).left x ∈ PrimeSpectrum.zeroLocus ({g} : Set A) :=
    (affinePrincipalDivisor_scheme_range A g) ▸ (Set.mem_range_self x)
  change (affinePrincipalDivisorMap A g).left x ∉ (affinePrincipalComplementOpen A g).ι.opensRange
  rw [(affinePrincipalComplementOpen A g).opensRange_ι]
  change (affinePrincipalDivisorMap A g).left x ∉ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A))
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact fun h => h hx

theorem affinePrincipalComplement_point_mem_range_iff (x : schemeComplexPoints (X A)) :
    x ∈ Set.range (schemeComplexPoints.map (affinePrincipalComplementInclusion A g)) ↔
      RegularFunctions.globalEvaluation x (affineTopEquation A g) ≠ 0 := by
  let U := affinePrincipalComplementOpen A g
  let o := Open.AffineIsoEvaluation.openPointHomeomorph (X A) U
  let : IsClosedImmersion (affinePrincipalDivisorMap A g).left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hd : schemeComplexPoints.underlying x ∈ PrimeSpectrum.zeroLocus ({g} : Set A) ↔
      RegularFunctions.globalEvaluation x (affineTopEquation A g) = 0 := by
    have h := (ClosedImmersion.PointRange.closedImmersion_point_mem_range_iff (affinePrincipalDivisorMap A g) x).symm
    rw [affinePrincipalDivisor_scheme_range] at h
    exact h.trans (affinePrincipalDivisorPoint_mem_range_iff A g x)
  have hU : x ∈ Open.AffineIsoEvaluation.analyticOpen (X A) U ↔
      RegularFunctions.globalEvaluation x (affineTopEquation A g) ≠ 0 := by
    change schemeComplexPoints.underlying x ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A)) ↔ _
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl,Set.mem_compl_iff,hd]
  constructor
  · rintro ⟨y,rfl⟩
    exact hU.mp (o y).property
  · intro hx
    refine ⟨o.symm ⟨x,hU.mpr hx⟩, ?_⟩
    exact congrArg Subtype.val (o.apply_symm_apply ⟨x,hU.mpr hx⟩)

#print axioms affinePrincipalComplement_point_mem_range_iff

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
