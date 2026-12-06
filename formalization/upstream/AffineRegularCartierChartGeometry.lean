import MumfordUpstream.AffineCartierClosedChartGeometry
import MumfordUpstream.AffineOpenComplexStructure
import MumfordUpstream.AffinePrincipalComplementPoints

/-! A genuine nonempty chart on a smooth Cartier divisor gives smooth
integral affine coordinate rings for both ambient and divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {Y : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Y.left)
  [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral D] [IsClosedImmersion i] [Smooth (i ≫ Y.hom)]
  (U : Y.left.affineOpens)

private abbrev A : CommRingCat.{0} := Γ(Y.left,U.1)
local instance : Algebra ℂ (A U) := specSectionScalarAlgebra Y.hom U.1

theorem affineRegularCartierChart_ringGeometry (x : D) (hx : i x ∈ U.1)
    (g : A U) (hg : i.ker.ideal U = Ideal.span {g}) :
    IsDomain (A U) ∧ Algebra.Smooth ℂ (A U) ∧
      IsDomain (hypersurfaceRing g) ∧ Algebra.Smooth ℂ (hypersurfaceRing g) := by
  let f := U.2.fromSpec
  have hU : i x ∈ Set.range f := by
    change i x ∈ Set.range U.2.fromSpec
    rwa [U.2.range_fromSpec]
  obtain ⟨p,hp⟩ := hU
  let : Nonempty (Spec (A U)) := ⟨p⟩
  let : IsIntegral (Spec (A U)) := isIntegral_of_isOpenImmersion f
  have hA : IsDomain (A U) := (affine_isIntegral_iff (A U)).mp inferInstance
  have hI : i.ker.comap f = (affineDivisorSchemeInclusion (A U) g).ker := by
    rw [ideal_comap_fromSpec_eq_affineQuotient U i.ker,hg]
    rfl
  have hpZ : p ∈ (i.ker.comap f).support := by
    rw [Scheme.IdealSheafData.support_comap]
    change f p ∈ (i.ker.support : Set Y.left)
    rw [hp,Scheme.Hom.support_ker]
    exact subset_closure (Set.mem_range_self x)
  rw [hI] at hpZ
  have hZ : p ∈ Set.range (affineDivisorSchemeInclusion (A U) g) := by
    let c := affineDivisorSchemeInclusion (A U) g
    let : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    have hEq : (c.ker.support : Set (affineComplexScheme (A U)).left) = Set.range c :=
      (Scheme.Hom.support_ker c).trans c.isClosedEmbedding.isClosed_range.closure_eq
    have hp : (show (affineComplexScheme (A U)).left from p) ∈
        (c.ker.support : Set (affineComplexScheme (A U)).left) := hpZ
    exact hEq ▸ hp
  obtain ⟨z,hz⟩ := hZ
  let : Nonempty (Spec (.of (hypersurfaceRing g))) := ⟨z⟩
  exact ⟨hA, affineFromSpec_ringSmooth Y U.2, affineCartierDivisorOpen_ringProperties i U g hg⟩

#print axioms affineRegularCartierChart_ringGeometry

/-- The chart's principal complement inherits the actual smooth
integral structure over the same complex base. -/
theorem affinePrincipalComplement_smoothIntegral
    (A₀ : Type) [CommRing A₀] [Algebra ℂ A₀] [IsDomain A₀] [Algebra.Smooth ℂ A₀]
    (g : A₀) (hg : IsRegular g) :
    IsIntegral (affinePrincipalComplementOver A₀ g).left ∧
      Smooth (affinePrincipalComplementOver A₀ g).hom := by
  let X := AffineComplexPoints.affineSchemeOver ℂ A₀
  let W := affinePrincipalComplementOpen A₀ g
  let η : PrimeSpectrum A₀ := ⟨⊥,inferInstance⟩
  have hη : η ∈ W := by
    change g ∉ (⊥ : Ideal A₀)
    exact (isRegular_iff_ne_zero.mp hg) ∘ Ideal.mem_bot.mp
  let : Nonempty W.toScheme := ⟨⟨η,hη⟩⟩
  let : IsIntegral X.left := inferInstance
  let : Smooth X.hom := inferInstance
  constructor
  · change IsIntegral W.toScheme
    exact isIntegral_of_isOpenImmersion W.ι
  · change Smooth (W.ι ≫ X.hom)
    infer_instance

#print axioms affinePrincipalComplement_smoothIntegral

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

