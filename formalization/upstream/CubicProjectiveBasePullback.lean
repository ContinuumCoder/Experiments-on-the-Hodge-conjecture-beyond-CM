import MumfordUpstream.CubicProjectiveBaseLocalization
import OAI.AlgebraicGeometry.Divisors.LineBundles.Projective.ScalarOpen

/-! Passage to a principal open in the base of polynomial projective
space is Cartesian on the actual schemes. -/

namespace MumfordUpstream.CubicProjectiveBasePullback

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousIdeal Graded
open CubicProjectiveBaseTransition CubicProjectiveBaseLocalization
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles.Projective.ScalarOpen.BundleCycles

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

set_option maxHeartbeats 480000

universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable (r : R) [IsLocalization.Away r S]

private abbrev C₅ := MvPolynomial.C (σ := Fin 5) (R := R)
private abbrev f := coefficientGraded (algebraMap R S)

private theorem localizedProjective_opensRange :
    Set.range (coefficientProjectiveMap (algebraMap R S)) =
      Proj.basicOpen (gradedCoordinates R) (C₅ R r) := by
  ext x
  change (∃ y : Proj (gradedCoordinates S), coefficientProjectiveMap (algebraMap R S) y = x) ↔
    C₅ R r ∉ x.asHomogeneousIdeal
  constructor
  · rintro ⟨y, rfl⟩ hx
    change f R S (C₅ R r) ∈ y.asHomogeneousIdeal at hx
    have hr := (IsLocalization.Away.algebraMap_isUnit (S := S) r).map (MvPolynomial.C (σ := Fin 5))
    rw [coefficientGraded_C] at hx
    exact y.isPrime.ne_top (y.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem hx hr)
  · intro hx
    let I := x.asHomogeneousIdeal.map (f R S)
    let : IsLocalization.Away (C₅ R r) (MvPolynomial (Fin 5) S) := by
      change IsLocalization (Submonoid.powers (C₅ R r)) (MvPolynomial (Fin 5) S)
      rw [← Submonoid.map_powers]
      exact MvPolynomial.isLocalization (σ := Fin 5) (Submonoid.powers r) S
    have hd : Disjoint (Submonoid.powers (C₅ R r) : Set (MvPolynomial (Fin 5) R))
        (x.asHomogeneousIdeal.toIdeal : Set (MvPolynomial (Fin 5) R)) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨n, rfl⟩ hz
      exact hx (x.isPrime.mem_of_pow_mem _ hz)
    have hI : I.toIdeal.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (C₅ R r)) _ _ x.isPrime hd
    have hc : I.comap (f R S) = x.asHomogeneousIdeal :=
      HomogeneousIdeal.toIdeal_injective
        (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (C₅ R r)) _ x.isPrime hd)
    have hir : ¬ (gradedCoordinates S)₊ ≤ I := by
      intro h
      apply x.not_irrelevant_le
      apply toIdeal_le_toIdeal_iff.mp
      refine MvPolynomialClosure.MvPolynomial.irrelevant_toIdeal_le_span_range_X.trans (Ideal.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      rw [← hc]
      change f R S (X i) ∈ I
      rw [coefficientGraded_X]
      exact h (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : (0 : ℕ) < 1) (MvPolynomial.isHomogeneous_X S i))
    refine ⟨⟨I, hI, hir⟩, ?_⟩
    apply ProjectiveSpectrum.ext
    exact hc

include r in
set_option backward.isDefEq.respectTransparency false in
/-- The principal localization of the base is pulled back by the
coefficient map on projective spectra. -/
theorem coefficientLocalization_isPullback :
    IsPullback (coefficientProjectiveMap (algebraMap R S)) (projectiveStructure S)
      (projectiveStructure R) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  have : IsOpenImmersion (coefficientProjectiveMap (algebraMap R S)) := coefficientLocalization_openImmersion r
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    IsOpenImmersion.of_isLocalization r
  refine (IsOpenImmersion.isPullback _ _ _ _ (coefficientProjectiveMap_over (algebraMap R S)) ?_).flip
  have hP : (coefficientProjectiveMap (algebraMap R S)).opensRange =
      Proj.basicOpen (gradedCoordinates R) (C₅ R r) :=
    TopologicalSpace.Opens.ext (localizedProjective_opensRange R S r)
  have h : (Spec.map (CommRingCat.ofHom (algebraMap R S))).opensRange = PrimeSpectrum.basicOpen r :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range S r)
  rw [hP, h]
  change (Proj.toSpecZero (gradedCoordinates R) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R ↥(gradedCoordinates R 0)))) ⁻¹ᵁ
    (PrimeSpectrum.basicOpen r : (Spec (.of R)).Opens) = _
  have hb : Spec.map (CommRingCat.ofHom (algebraMap R ↥(gradedCoordinates R 0))) ⁻¹ᵁ
      (PrimeSpectrum.basicOpen r : (Spec (.of R)).Opens) =
      PrimeSpectrum.basicOpen (algebraMap R ↥(gradedCoordinates R 0) r) := rfl
  rw [Scheme.Hom.comp_preimage, hb, projectiveToSpecZero_preimage]
  rfl

#print axioms coefficientLocalization_isPullback

end

end MumfordUpstream.CubicProjectiveBasePullback
