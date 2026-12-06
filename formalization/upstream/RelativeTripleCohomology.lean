import OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
import Mathlib.CategoryTheory.Abelian.Basic

/-! The singular cochain sequence of a triple of actual subspaces. -/

namespace MumfordUpstream.RelativeTripleLift

open CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [Ring R] (M : ModuleCat.{0} R)
variable (X : TopCat.{0}) {A B : Set X} (h : A ⊆ B)

private abbrev i := subspaceInclusion X B
private abbrev A' := (i X (B := B)) ⁻¹' A

include h in
private theorem smaller_isIso : IsIso (subspaceMap (i X (B := B))
    (A := A' X (A := A) (B := B)) (B := A) (fun _ hx => hx)) := by
  let g : TopCat.of A ⟶ TopCat.of (A' X (A := A) (B := B)) := TopCat.ofHom
    ⟨fun x => ⟨⟨x.val, h x.property⟩, x.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  refine ⟨⟨g, ?_, ?_⟩⟩ <;> apply TopCat.ext <;> intro x <;> rfl

private abbrev smallRestriction :=
  relativeSingularCochainsMap M (i X (B := B))
    (A := A' X (A := A) (B := B)) (B := A) (fun _ hx => hx)

private abbrev relativeInclusion :=
  relativeSingularCochainsMap M (𝟙 X) (A := A) (B := B) (fun _ hx => h hx)

private theorem restrictionSquare :
    subspaceCochainRestriction M X B ≫ subspaceCochainRestriction M (TopCat.of B) (A' X (A := A) (B := B)) =
      subspaceCochainRestriction M X A ≫ Functor.singularPullback M
        (subspaceMap (i X (B := B)) (A := A' X (A := A) (B := B)) (B := A) (fun _ hx => hx)) := by
  rw [← Functor.singularPullback_comp, ← Functor.singularPullback_comp, subspaceMap_inclusion]

private theorem inclusion_ι :
    relativeInclusion M X h ≫ relativeCochainInclusion M X A = relativeCochainInclusion M X B := by
  rw [relativeCochainInclusion_naturality, Functor.singularPullback_id, Category.comp_id]

private theorem restriction_ι :
    smallRestriction M X (A := A) (B := B) ≫
      relativeCochainInclusion M (TopCat.of B) (A' X (A := A) (B := B)) =
      relativeCochainInclusion M X A ≫ subspaceCochainRestriction M X B :=
  relativeCochainInclusion_naturality _ _ _

private theorem inclusion_restriction :
    relativeInclusion M X h ≫ smallRestriction M X (A := A) (B := B) = 0 := by
  rw [← cancel_mono (relativeCochainInclusion M (TopCat.of B) (A' X (A := A) (B := B))),
    Category.assoc, restriction_ι, ← Category.assoc, inclusion_ι,
    relativeCochainInclusion_restriction, zero_comp]

private def triple : ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk (relativeInclusion M X h) (smallRestriction M X) (inclusion_restriction M X h)

private theorem relativeTriple_shortExact : (triple M X h).ShortExact := by
  let r := subspaceCochainRestriction M X B
  let s := subspaceCochainRestriction M (TopCat.of B) (A' X (A := A) (B := B))
  let a := relativeCochainInclusion M X A
  let b := relativeCochainInclusion M X B
  let c := relativeCochainInclusion M (TopCat.of B) (A' X (A := A) (B := B))
  let S := triple M X h
  have hs : S.g ≫ c = a ≫ r := restriction_ι M X
  have hf : S.f ≫ a = b := inclusion_ι M X h
  have hm : Mono S.f := mono_of_mono_fac hf
  let t := PullbackCone.mk a S.g hs.symm
  have hlim : IsLimit t := by
    let j := subspaceMap (i X (B := B)) (A := A' X (A := A) (B := B)) (B := A) (fun _ hx => hx)
    let : IsIso j := smaller_isIso X h
    let : IsIso (Functor.singularPullback M j) := inferInstanceAs
      (IsIso ((Functor.singularCochainsFunctor M).map j.op))
    refine PullbackCone.IsLimit.mk _ (fun p => kernel.lift (subspaceCochainRestriction M X A) p.fst ?_) ?_ ?_ ?_
    · rw [← cancel_mono (Functor.singularPullback M j), Category.assoc, ← restrictionSquare,
        ← Category.assoc, p.condition, Category.assoc, relativeCochainInclusion_restriction, comp_zero, zero_comp]
    · intro p
      exact kernel.lift_ι _ _ _
    · intro p
      rw [← cancel_mono c, Category.assoc, hs, ← Category.assoc, kernel.lift_ι, p.condition]
    · intro p l h₁ _
      rw [← cancel_mono a, kernel.lift_ι]
      exact h₁
  let : Epi S.g := Abelian.epi_snd_of_isLimit _ _ hlim
  let : Mono S.f := hm
  refine ⟨S.exact_of_f_is_kernel ?_⟩
  apply KernelFork.IsLimit.ofι' S.f S.zero
  intro Y u hu
  refine ⟨kernel.lift r (u ≫ a) ?_, ?_⟩
  · rw [Category.assoc, ← hs, ← Category.assoc, hu, zero_comp]
  · rw [← cancel_mono a, Category.assoc, hf, kernel.lift_ι]

/-- A relative singular class lifts to cohomology with smaller support
when its restriction to the enlarged open is zero. -/
theorem relativeClass_lift (n : ℕ) (x : relativeSingularCohomology M X A n)
    (hx : relativeSingularCohomologyMap M (i X (B := B))
      (A := A' X (A := A) (B := B)) (B := A) (fun _ hy => hy) n x = 0) :
    ∃ y : relativeSingularCohomology M X B n,
      relativeSingularCohomologyMap M (𝟙 X) (A := A) (B := B) (fun _ hy => h hy) n y = x := by
  let K := triple M X h
  have hExact : (K.map (HomologicalComplex.homologyFunctor _ _ n)).Exact :=
    (relativeTriple_shortExact M X h).homology_exact₂ n
  apply (LinearMap.mem_range).mp
  change x ∈ ((K.map (HomologicalComplex.homologyFunctor _ _ n)).f).hom.range
  rw [hExact.moduleCat_range_eq_ker]
  exact LinearMap.mem_ker.mpr hx

include h in
/-- Removing the additional closed support preserves the relative group
when its two adjacent cohomology groups vanish. -/
theorem relativeClass_restrict_isIso_of_support_isZero (n : ℕ)
    (h₀ : IsZero (relativeSingularCohomology M X B n))
    (h₁ : IsZero (relativeSingularCohomology M X B (n + 1))) :
    IsIso (relativeSingularCohomologyMap M (i X (B := B))
      (A := A' X (A := A) (B := B)) (B := A) (fun _ hy => hy) n) := by
  let K := triple M X h
  let f := (K.map (HomologicalComplex.homologyFunctor _ _ n)).g
  let e := relativeTriple_shortExact M X h
  let : Mono f := (e.homology_exact₂ n).mono_g (h₀.eq_zero_of_src _)
  let : Epi f := (e.homology_exact₃ n (n + 1) rfl).epi_f (h₁.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi f

#print axioms relativeClass_lift
#print axioms relativeClass_restrict_isIso_of_support_isZero

end
end MumfordUpstream.RelativeTripleLift
