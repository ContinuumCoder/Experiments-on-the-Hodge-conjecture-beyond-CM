import MumfordUpstream.CubicFacetComplementHomotopy
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

/-! Odd cohomology of the affine Newton complement is supported on
the two coordinate axes in its parameter plane. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open CategoryTheory Polynomial Set
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (κ δ : ℂ) (φ ψ : ℂ[X])

private abbrev equation (x : FacetCoordinates) :=
  facetEquation κ δ φ ψ x.1 x.2.1 x.2.2.1 x.2.2.2

def facetComplement : TopCat := TopCat.of {x : FacetCoordinates // equation κ δ φ ψ x ≠ 0}

private abbrev Y := facetComplement κ δ φ ψ

/-- For nonzero cubic coefficient, this is the union (q=0) and
(r=0) inside the actual complement. -/
def facetAxisSupport : Set (Y (κ := κ) (δ := δ) (φ := φ) (ψ := ψ)) :=
  {x | κ * x.val.2.2.1 * x.val.2.2.2 = 0}

theorem facetAxisSupport_eq_union (hκ : κ ≠ 0) :
    facetAxisSupport κ δ φ ψ = {x | x.val.2.2.1 = 0} ∪ {x | x.val.2.2.2 = 0} := by
  ext x
  simp [facetAxisSupport, hκ, mul_eq_zero]

private def flipCoordinates (x : FacetCoordinates) : FacetCoordinates := (-x.1, x.2)

private theorem flipCoordinates_eq (x : FacetCoordinates) :
    equation κ δ φ ψ (flipCoordinates x) = equation κ δ φ ψ x := by
  simp [equation, flipCoordinates, facetEquation]

def facetComplementSign : Y (κ := κ) (δ := δ) (φ := φ) (ψ := ψ) ⟶
    Y (κ := κ) (δ := δ) (φ := φ) (ψ := ψ) := by
  let f : Y (κ := κ) (δ := δ) (φ := φ) (ψ := ψ) → FacetCoordinates := fun x => flipCoordinates x.val
  have h (x : Y (κ := κ) (δ := δ) (φ := φ) (ψ := ψ)) : equation κ δ φ ψ (f x) ≠ 0 := by
    change equation κ δ φ ψ (flipCoordinates x.val) ≠ 0
    rw [flipCoordinates_eq]
    exact x.property
  exact TopCat.ofHom ⟨fun x => ⟨f x, h x⟩,
    ((continuous_subtype_val.fst.neg).prodMk continuous_subtype_val.snd).subtype_mk _⟩

private def removeAxesIso :
    TopCat.of ((facetAxisSupport κ δ φ ψ)ᶜ : Set (Y (κ := κ) (δ := δ) (φ := φ) (ψ := ψ))) ≅
      puncturedFacet κ δ φ ψ := by
  let U := (facetAxisSupport κ δ φ ψ)ᶜ
  apply TopCat.isoOfHomeo
  refine ⟨{
    toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
    left_inv := fun x => by rfl
    right_inv := fun x => by rfl
   }, ?_, ?_⟩
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · exact (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem axesInclusion_comp_sign :
    (removeAxesIso κ δ φ ψ).hom ≫ facetSign κ δ φ ψ ≫ (removeAxesIso κ δ φ ψ).inv ≫
      subspaceInclusion (Y (κ := κ) (δ := δ) (φ := φ) (ψ := ψ)) (facetAxisSupport κ δ φ ψ)ᶜ =
    subspaceInclusion (Y (κ := κ) (δ := δ) (φ := φ) (ψ := ψ)) (facetAxisSupport κ δ φ ψ)ᶜ ≫
      facetComplementSign κ δ φ ψ := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change (facetSign κ δ φ ψ ((removeAxesIso κ δ φ ψ).hom x)).val = flipCoordinates x.val.val
  rw [facetSign_coordinates]
  rfl

/-- An odd Betti class of the affine complement comes from genuine
relative cohomology with support on the union of the axes. -/
theorem odd_facetClass_has_axisSupport (n : ℕ)
    (a : Basic.singularCohomology (ModuleCat.of ℂ ℂ) (facetComplement κ δ φ ψ) n)
    (ha : Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ)
      (facetComplementSign κ δ φ ψ) n a = -a) :
    ∃ u, relativeCohomologyInclusion (ModuleCat.of ℂ ℂ) (facetComplement κ δ φ ψ)
      (facetAxisSupport κ δ φ ψ)ᶜ n u = a := by
  let C := ModuleCat.of ℂ ℂ
  let i := subspaceInclusion (facetComplement κ δ φ ψ) (facetAxisSupport κ δ φ ψ)ᶜ
  let e := removeAxesIso κ δ φ ψ
  let s := facetSign κ δ φ ψ
  let j := facetComplementSign κ δ φ ψ
  let f := Functor.singularCohomologyPullback C i n
  have h := congrArg (fun g => Functor.singularCohomologyPullback C g n)
    (axesInclusion_comp_sign κ δ φ ψ)
  change Functor.singularCohomologyPullback C (e.hom ≫ s ≫ e.inv ≫ i) n =
    Functor.singularCohomologyPullback C (i ≫ j) n at h
  rw [Functor.singularCohomologyPullback_comp C e.hom (s ≫ e.inv ≫ i) n,
    Functor.singularCohomologyPullback_comp C s (e.inv ≫ i) n,
    facetSign_singularCohomology_eq, Functor.singularCohomologyPullback_id, Category.comp_id] at h
  have he := Functor.singularCohomologyPullback_comp C e.hom (e.inv ≫ i) n
  rw [← he, Iso.hom_inv_id_assoc, Functor.singularCohomologyPullback_comp] at h
  have hneg : f a = -(f a) := by
    have h' := ConcreteCategory.congr_hom h a
    change f a = f (Functor.singularCohomologyPullback C j n a) at h'
    rw [ha, map_neg] at h'
    exact h'
  have hzero : f a = 0 := by
    have h2 : (2 : ℂ) • f a = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  apply LinearMap.mem_range.mp
  rw [relativeCohomology_range_inclusion, LinearMap.mem_ker]
  exact hzero

#print axioms facetAxisSupport_eq_union
#print axioms odd_facetClass_has_axisSupport

end

end MumfordUpstream.CubicFacetPoleResidues
