import MumfordUpstream.RelativeAffineOpenGeometry
import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves

/-! Coordinate rings of actual closed strata inside an affine window. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

/-- The affine chart of a closed immersion is its quotient by the
kernel ideal on the ambient affine open. -/
theorem exists_closedImmersionAffineOpen_map {X T : Scheme.{0}} (i : T ⟶ X)
    [IsClosedImmersion i] (U : X.affineOpens) :
    ∃ j : Spec (.of (Γ(X,U.1) ⧸ i.ker.ideal U)) ⟶ T, IsOpenImmersion j ∧
      j ≫ i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U))) ≫ U.2.fromSpec := by
  let e := asIso i.toImage
  have he : e.inv ≫ i = i.imageι :=
    (congrArg (e.inv ≫ ·) i.toImage_imageι.symm).trans (e.inv_hom_id_assoc _)
  exact ⟨i.ker.subschemeCover.f U ≫ e.inv, inferInstance, by
    rw [Category.assoc,he]
    exact idealAffineOpen_comp_ι i.ker U⟩

/-- A complex point above the quotient locus lifts uniquely through
the quotient, with no algebraic-closure or point-choice issue. -/
theorem exists_quotientCharacter_of_primeRange {R : Type} [CommRing R] [Algebra ℂ R]
    (I : Ideal R) (x : affineComplexPoints R)
    (hx : x.toPrimeSpectrum ∈ range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) :
    ∃ y : affineComplexPoints (R ⧸ I), y.comp (Ideal.Quotient.mkₐ ℂ I) = x := by
  obtain ⟨z,hz⟩ := hx
  have hI : ∀ a ∈ I, x a = 0 := by
    intro a ha
    have hp : a ∈ ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) z).asIdeal := by
      change Ideal.Quotient.mk I a ∈ z.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact Ideal.zero_mem _
    rw [hz] at hp
    exact hp
  exact ⟨Ideal.Quotient.liftₐ I x hI,by ext a; rfl⟩

theorem affineQuotient_map_over {X T : CS} (U : X.left.affineOpens) (I : X.left.IdealSheafData)
    (v : T ⟶ X) (j : Spec (.of (Γ(X.left,U.1) ⧸ I.ideal U)) ⟶ T.left)
    (h : j ≫ v.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.2.fromSpec) :
    j ≫ T.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Γ(X.left,U.1) ⧸ I.ideal U))) := by
  have hj := (schemeComplexPoints.affineOpenSchemeMap X U.1 U.2).w
  change U.2.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X.left,U.1))) at hj
  rw [← v.w,← Category.assoc,h,Category.assoc,hj,← Spec.map_comp]
  rfl

theorem affinePoint_mem_idealSubscheme_iff {X : CS} (U : X.left.affineOpens)
    (I : X.left.IdealSheafData) (x : affineComplexPoints Γ(X.left,U.1)) :
    (schemeComplexPoints.affineOpenPointMap X U.1 U.2 x).underlying ∈ range I.subschemeι ↔
      x ∈ range (affineComplexPoints.comap (Ideal.Quotient.mkₐ ℂ (I.ideal U))) := by
  have hPoint : (schemeComplexPoints.affineOpenPointMap X U.1 U.2 x).underlying =
      U.2.fromSpec x.toPrimeSpectrum :=
    schemeComplexPoints.underlying_affinePointMap
      (CommAlgCat.of ℂ Γ(X.left,U.1)) (schemeComplexPoints.affineOpenSchemeMap X U.1 U.2) x
  rw [hPoint]
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))
  constructor
  · intro hx
    have hxU : U.2.fromSpec x.toPrimeSpectrum ∈ U.1 :=
      U.2.range_fromSpec.le (mem_range_self _)
    have hIn : U.2.fromSpec x.toPrimeSpectrum ∈ range (I.subschemeCover.f U ≫ I.subschemeι) :=
      (range_idealAffineOpen_comp_ι I U).ge ⟨hxU,hx⟩
    rw [idealAffineOpen_comp_ι] at hIn
    obtain ⟨z,hz⟩ := hIn
    have hz' : q z = x.toPrimeSpectrum := U.2.fromSpec.isOpenEmbedding.injective hz
    exact exists_quotientCharacter_of_primeRange (I.ideal U) x ⟨z,hz'⟩
  · rintro ⟨y,rfl⟩
    have hy : U.2.fromSpec (affineComplexPoints.toPrimeSpectrum (y.comp (Ideal.Quotient.mkₐ ℂ (I.ideal U)))) ∈
        range (I.subschemeCover.f U ≫ I.subschemeι) := by
      rw [idealAffineOpen_comp_ι]
      exact ⟨y.toPrimeSpectrum,rfl⟩
    exact ((range_idealAffineOpen_comp_ι I U).le hy).2

#print axioms exists_closedImmersionAffineOpen_map
#print axioms exists_quotientCharacter_of_primeRange
#print axioms affineQuotient_map_over
#print axioms affinePoint_mem_idealSubscheme_iff

end
end MumfordUpstream.RelativeBoundaryCoordinates
