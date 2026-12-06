import MumfordUpstream.AffineCartierClosedChartGeometry
import MumfordUpstream.OrdinaryExteriorFromSpecSections
import MumfordUpstream.AffinePrincipalComplementPoints

/-! The principal complement of a normalized Cartier chart is the
inverse image of the original algebraic complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AffineNativeForms
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open CubicAlgebraicDivisorOverlap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable {Y V : Over complexBase} {D : Scheme.{0}} (i : D ⟶ Y.left)
  [IsClosedImmersion i] (j : V ⟶ Y) [IsOpenImmersion j.left]
  (U : Y.left.affineOpens)

private abbrev A := Γ(Y.left,U.1)
local instance affineScalars : Algebra ℂ (A U) := specSectionScalarAlgebra Y.hom U.1

variable (g : A U) (hg : i.ker.ideal U = Ideal.span {g})
variable (hJ : Set.range j.left = (Set.range i)ᶜ)

private abbrev f := overAffineFromSpec Y U.2
private abbrev k := affinePrincipalComplementInclusion (A U) g

include hg hJ in
theorem affineCartierComplement_preimage :
    Set.range (k U g).left = (f U).left ⁻¹' Set.range j.left := by
  have hI : i.ker.comap U.2.fromSpec =
      (affineDivisorSchemeInclusion (A U) g).ker := by
    rw [ideal_comap_fromSpec_eq_affineQuotient U i.ker,hg]
    rfl
  have hZ : (f U).left ⁻¹' Set.range i =
      PrimeSpectrum.zeroLocus ({g} : Set (A U)) := by
    rw [← i.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
    change (↑(i.ker.support.preimage U.2.fromSpec.continuous) : Set (Spec (.of (A U)))) = _
    rw [← Scheme.IdealSheafData.support_comap, hI]
    exact (affineQuotientIdeal_support (Ideal.span {g})).trans
      (PrimeSpectrum.zeroLocus_span {g})
  have hRange : Set.range (k U g).left =
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (A U))) := by
    change Set.range (affinePrincipalComplementOpen (A U) g).ι = _
    rw [← Scheme.Hom.coe_opensRange,(affinePrincipalComplementOpen (A U) g).opensRange_ι]
  rw [hJ,hRange,PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact congrArg Set.compl hZ.symm

include hg hJ in
private theorem chartComplement_range_subset (y : (affinePrincipalComplementOver (A U) g).left) :
    ((k U g) ≫ f U).left y ∈ (j.left.opensRange : Set Y.left) := by
  rw [Scheme.Hom.coe_opensRange]
  have h := Set.mem_range_self (f := (k U g).left) y
  rw [affineCartierComplement_preimage i j U g hg hJ] at h
  exact h

/-- The canonical immersion from the chart complement to the original complement. -/
def affineCartierComplementLift : affinePrincipalComplementOver (A U) g ⟶ V :=
  Over.homMk (IsOpenImmersion.lift j.left ((k U g) ≫ f U).left
      (Set.range_subset_iff.mpr (chartComplement_range_subset i j U g hg hJ))) (by
    rw [← j.w, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact ((k U g) ≫ f U).w)

theorem affineCartierComplementLift_comp :
    affineCartierComplementLift i j U g hg hJ ≫ j = k U g ≫ f U :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

instance affineCartierComplementLift_isOpenImmersion :
    IsOpenImmersion (affineCartierComplementLift i j U g hg hJ).left := by
  let u := affineCartierComplementLift i j U g hg hJ
  have hu : u.left ≫ j.left = (k U g).left ≫ (f U).left :=
    congrArg (fun a : affinePrincipalComplementOver (A U) g ⟶ Y => a.left)
      (affineCartierComplementLift_comp i j U g hg hJ)
  let : IsOpenImmersion (u.left ≫ j.left) := hu.symm ▸
    inferInstanceAs (IsOpenImmersion ((k U g).left ≫ (f U).left))
  exact IsOpenImmersion.of_comp u.left j.left

#print axioms affineCartierComplement_preimage
#print axioms affineCartierComplementLift_comp
#print axioms affineCartierComplementLift_isOpenImmersion

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

