import MumfordUpstream.GeometricConiveau
import OAI.AlgebraicTopology.Duality.Poincare.SupportCohomologyMayerVietoris

/-! # Localization at finitely many fibres of the compact family -/

namespace MumfordUpstream.CurveDeletedFiberSupport

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Set
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare.SupportCohomologyMayerVietoris

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- The actual map from cohomology with closed support to ambient cohomology. -/
abbrev forgetSupported (X : TopCat.{0}) (K : Set X) (n : ℕ) :=
  relativeCohomologyInclusion Q X Kᶜ n

private theorem emptySupport_isZero (X : TopCat.{0}) (n : ℕ) :
    IsZero (rationalSupportCohomology X ∅ n) := by
  let e : TopCat.of (univ : Set X) ≅ X := TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  have h : subspaceInclusion X univ = e.hom := rfl
  let : IsIso (subspaceInclusion X univ) := h ▸ inferInstanceAs (IsIso e.hom)
  let : IsIso (subspaceCochainRestriction Q X univ) := by
    change IsIso ((Functor.singularCochainsFunctor Q).map (subspaceInclusion X univ).op)
    infer_instance
  have hz := isZero_kernel_of_mono (subspaceCochainRestriction Q X univ)
  have hH : IsZero (relativeSingularCohomology Q X univ n) :=
    (homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).map_isZero hz
  simpa only [rationalSupportCohomology, compl_empty] using hH

/-- Forgetting support is compatible with the actual enlargement map. -/
theorem enlargement_forget (X : TopCat.{0}) {K L : Set X} (h : K ⊆ L) (n : ℕ) :
    supportCohomologyEnlargement X h n ≫ forgetSupported X L n = forgetSupported X K n := by
  let h' : MapsTo (𝟙 X) Lᶜ Kᶜ := fun z hz hz' => hz (h hz')
  have e := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (relativeCochainInclusion_naturality Q (𝟙 X) h')
  simp only [HomologicalComplex.homologyMap_comp, Functor.singularPullback_id,
    Category.comp_id] at e
  exact e

/-- Mayer--Vietoris decomposes every relative class on a disjoint union of
closed supports as a sum of the two actual support enlargements. -/
theorem unionSupport_class_decomposition (X : TopCat.{0}) {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : Disjoint K L) (n : ℕ)
    (a : rationalSupportCohomology X (K ∪ L) n) :
    ∃ (u : rationalSupportCohomology X K n) (v : rationalSupportCohomology X L n),
      a = supportCohomologyEnlargement X subset_union_left n u +
        supportCohomologyEnlargement X subset_union_right n v := by
  let M := supportCohomologyMayerVietorisSecond X K L n
  have hz : IsZero (rationalSupportCohomology X (K ∩ L) (n + 1)) := by
    rw [disjoint_iff_inter_eq_empty.mp hKL]
    exact emptySupport_isZero X (n + 1)
  have ha : a ∈ LinearMap.range M.hom := by
    rw [supportCohomologyMayerVietoris_range_second X K L hK hL n, LinearMap.mem_ker]
    have hd := hz.eq_zero_of_tgt (supportCohomologyMayerVietorisBoundary X K L hK hL n)
    rw [hd]
    rfl
  obtain ⟨w, hw⟩ := ha
  let u := (biprod.fst : _ ⊞ _ ⟶ rationalSupportCohomology X K n) w
  let v := (biprod.snd : _ ⊞ _ ⟶ rationalSupportCohomology X L n) w
  let e := supportCohomologyEnlargement X (subset_union_left : K ⊆ K ∪ L) n
  let f := supportCohomologyEnlargement X (subset_union_right : L ⊆ K ∪ L) n
  refine ⟨u, -v, hw.symm.trans ?_⟩
  change (biprod.desc e (-f)) w = e u + f (-v)
  have he : biprod.desc e (-f) = biprod.fst ≫ e + biprod.snd ≫ (-f) := by
    apply biprod.hom_ext'
    all_goals simp [Preadditive.comp_add]
  rw [he]
  change e.hom u + (-f).hom v = e.hom u + f.hom (-v)
  rw [ModuleCat.hom_neg, LinearMap.neg_apply, map_neg]

private theorem abs_support_union (X : TopCat.{0}) {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : Disjoint K L) (n : ℕ) :
    (forgetSupported X (K ∪ L) n).hom.range =
      (forgetSupported X K n).hom.range ⊔ (forgetSupported X L n).hom.range := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨u, v, hu⟩ := unionSupport_class_decomposition X hK hL hKL n z
    apply Submodule.mem_sup.mpr
    refine ⟨forgetSupported X K n u, ⟨u, rfl⟩, forgetSupported X L n v, ⟨v, rfl⟩, ?_⟩
    rw [hu, map_add]
    exact congrArg₂ (· + ·)
      (ConcreteCategory.congr_hom (enlargement_forget X subset_union_left n) u).symm
      (ConcreteCategory.congr_hom (enlargement_forget X subset_union_right n) v).symm
  · apply sup_le
    · rintro _ ⟨u, rfl⟩
      exact ⟨supportCohomologyEnlargement X subset_union_left n u,
        ConcreteCategory.congr_hom (enlargement_forget X subset_union_left n) u⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨supportCohomologyEnlargement X subset_union_right n v,
        ConcreteCategory.congr_hom (enlargement_forget X subset_union_right n) v⟩

/-- The kernel of restriction after deleting finitely many base points is
exactly generated by cohomology supported on the individual fibres. -/
private theorem deletedFibres_support_range {X B : TopCat.{0}} [T1Space B]
    (p : X ⟶ B) (D : Finset B) (n : ℕ) :
    (forgetSupported X (p ⁻¹' (D : Set B)) n).hom.range =
      ⨆ b ∈ D, (forgetSupported X (p ⁻¹' {b}) n).hom.range := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, preimage_empty]
    have h := (emptySupport_isZero X n).eq_zero_of_src (forgetSupported X ∅ n)
    simp [h]
  | @insert b D hb hD =>
    have hD' : IsClosed (p ⁻¹' (D : Set B)) := D.finite_toSet.isClosed.preimage p.hom.continuous
    have hb' : IsClosed (p ⁻¹' ({b} : Set B)) := isClosed_singleton.preimage p.hom.continuous
    have hDis : Disjoint (p ⁻¹' ({b} : Set B)) (p ⁻¹' (D : Set B)) :=
      (Set.disjoint_singleton_left.mpr (show b ∉ (D : Set B) from hb)).preimage p
    rw [Finset.coe_insert, ← Set.singleton_union, preimage_union, abs_support_union X hb' hD' hDis n, hD]
    simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]

/-- The kernel of restriction after deleting finitely many base points is
exactly generated by cohomology supported on the individual fibres. -/
theorem deletedFibres_restriction_kernel {X B : TopCat.{0}} [T1Space B]
    (p : X ⟶ B) (D : Finset B) (n : ℕ) :
    (subspaceCohomologyRestriction Q X (p ⁻¹' (D : Set B)ᶜ) n).hom.ker =
      ⨆ b ∈ D, (forgetSupported X (p ⁻¹' {b}) n).hom.range := by
  have hOpen : p ⁻¹' (D : Set B)ᶜ = (p ⁻¹' (D : Set B))ᶜ := rfl
  rw [hOpen, ← relativeCohomology_range_inclusion]
  exact deletedFibres_support_range p D n

#print axioms deletedFibres_restriction_kernel

end

end MumfordUpstream.CurveDeletedFiberSupport
