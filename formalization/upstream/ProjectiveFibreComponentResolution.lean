import MumfordUpstream.ProjectiveRationalConnectedness
import MumfordUpstream.ProjectiveResolutionDimension
import MumfordUpstream.ProjectiveCommonMarkedResolution
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong
import OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle

/-! Resolving a reduced fibre component and comparing its birational
open with any integral open of the original fibre that meets it. -/

namespace MumfordUpstream.ProjectiveFibreComponentResolution

open AlgebraicGeometry CategoryTheory Limits Order Set TopologicalSpace
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open Mumford.Betti
open ProjectiveResolutionDimension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase

def componentSupport {F : Scheme.{0}} (C : irreducibleComponents F) : IrreducibleCloseds F :=
  ⟨C.val, C.property.1, isClosed_of_mem_irreducibleComponents C.val C.property⟩

abbrev componentScheme {F : Scheme.{0}} (C : irreducibleComponents F) :=
  reducedSupportScheme (componentSupport C)

abbrev componentInclusion {F : Scheme.{0}} (C : irreducibleComponents F) :
    componentScheme C ⟶ F := reducedSupportι (componentSupport C)

abbrev componentOver (F : CS) (C : irreducibleComponents F.left) : CS :=
  Over.mk (componentInclusion C ≫ F.hom)

theorem componentInclusion_genericPoint {F : Scheme.{0}} (C : irreducibleComponents F) :
    componentInclusion C (genericPoint (componentScheme C)) = componentGenericPoint F C := by
  rw [reducedSupport_genericPoint_eq]
  rfl

private theorem range_subset_component_of_open_meets {F U : Scheme.{0}}
    (C : irreducibleComponents F) (v : U ⟶ F) [IsIntegral U] [IsOpenImmersion v]
    (h : (range v ∩ C.val).Nonempty) : range v ⊆ range (componentInclusion C) := by
  let z := componentGenericPoint F C
  have hGen : IsGenericPoint z C.val :=
    C.property.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C.val C.property)
  have hz : z ∈ range v :=
    (hGen.mem_open_set_iff v.isOpenEmbedding.isOpen_range).mpr (by rwa [inter_comm])
  obtain ⟨x, hx⟩ := hz
  have hs : v (genericPoint U) ⤳ z := hx ▸
    ((genericPoint_spec U).specializes (mem_univ x)).map v.continuous
  let _ : PartialOrder F := specializationOrder F
  have heq : z = v (genericPoint U) :=
    ((coheight_eq_zero.mp (componentGenericPoint_coheight F C)).eq_of_ge
      (Scheme.le_iff_specializes.mpr hs)).symm
  rintro _ ⟨y, rfl⟩
  rw [range_reducedSupportι]
  change v y ∈ C.val
  change closure {z} = C.val at hGen
  rw [← hGen, ← specializes_iff_mem_closure, heq]
  exact ((genericPoint_spec U).specializes (mem_univ y)).map v.continuous

theorem commonNonemptyOpen_of_resolved_component
    {F : CS} (C : irreducibleComponents F.left) {D : Variety}
    (r : D.toOver ⟶ componentOver F C) (e : D.carrier.PartialIso (componentScheme C))
    (he : e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι)
    {T : CS} (v : T ⟶ F) (hI : IsIntegral T.left) (hOpen : IsOpenImmersion v.left)
    (hMeet : (range v.left ∩ C.val).Nonempty) :
    CommonNonemptyOpen D.toOver T := by
  let i := componentInclusion C
  let _ : IsIntegral T.left := hI
  let _ : IsOpenImmersion v.left := hOpen
  let a := pullback.fst v.left i
  let b := pullback.snd v.left i
  let _ : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst v.left i))
  let _ : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.snd v.left i))
  have haRange : range a = univ := by
    rw [Scheme.Pullback.range_fst]
    exact eq_univ_iff_forall.mpr fun x =>
      range_subset_component_of_open_meets C v.left hMeet (mem_range_self x)
  let _ : Surjective a := ⟨range_eq_univ.mp haRange⟩
  let _ : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  let w := inv a ≫ b
  have hw : w ≫ i = v.left := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  let _ : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion (inv a ≫ b))
  let U := w ⁻¹ᵁ e.target
  have hV : (range w).Nonempty := by
    obtain ⟨y, hy⟩ := hMeet
    obtain ⟨x, _⟩ := hy.1
    exact ⟨w x, mem_range_self x⟩
  have hUV : (range w ∩ e.target).Nonempty :=
    e.dense_target.inter_open_nonempty _ w.isOpenEmbedding.isOpen_range hV
  obtain ⟨y, ⟨x, rfl⟩, hy⟩ := hUV
  let _ : Nonempty U := ⟨⟨x,hy⟩⟩
  have hTarget : range (U.ι ≫ w) ⊆ range e.target.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨w z.val, z.property⟩, rfl⟩
  let u := IsOpenImmersion.lift e.target.ι (U.ι ≫ w) hTarget
  have hu : u ≫ e.target.ι = U.ι ≫ w := IsOpenImmersion.lift_fac _ _ _
  let _ : IsOpenImmersion (u ≫ e.target.ι) := hu.symm ▸ inferInstance
  let _ : IsOpenImmersion u := IsOpenImmersion.of_comp u e.target.ι
  let k := u ≫ e.iso.inv ≫ e.source.ι
  have hk : k ≫ r.left = U.ι ≫ w := by
    rw [Category.assoc, Category.assoc, he, ← Category.assoc (e.iso.inv), e.iso.inv_hom_id,
      Category.id_comp, hu]
  let V := Over.mk (U.ι ≫ T.hom)
  let a₀ : V ⟶ D.toOver := Over.homMk k (by
    change k ≫ D.toOver.hom = _
    rw [← r.w, ← Category.assoc, hk]
    change (U.ι ≫ w) ≫ i ≫ F.hom = _
    rw [Category.assoc, ← Category.assoc w, hw, v.w]
    rfl)
  let b₀ : V ⟶ T := Over.homMk U.ι rfl
  exact ⟨V, (inferInstance : Nonempty U), a₀, b₀,
    (inferInstance : IsOpenImmersion k), (inferInstance : IsOpenImmersion U.ι)⟩

/-- A resolution is surjective on complex points of the reduced
component because its dense-open isomorphism has proper image. -/
theorem resolution_map_complexPoints_surjective
    {F : CS} (C : irreducibleComponents F.left) {D : Variety}
    (r : D.toOver ⟶ componentOver F C) (hr : IsProper r.left)
    (e : D.carrier.PartialIso (componentScheme C))
    (he : e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι) :
    Function.Surjective
      (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.map r) := by
  let _ : IsProper r.left := hr
  exact schemeComplexPoints_map_surjective_of_properPartialIso r e he

#print axioms commonNonemptyOpen_of_resolved_component
#print axioms resolution_map_complexPoints_surjective

end

end MumfordUpstream.ProjectiveFibreComponentResolution
