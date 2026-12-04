import Mumford.CurveDerivedPushforward
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-! # Rational cohomology of finite direct images -/

namespace Mumford.FiniteDirectImage

open CategoryTheory Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance {E X : TopCat.{0}} (f : E ⟶ X) : (rationalSheafPushforward f).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    rfl

/-- Direct image of rational sheaves by a closed map with finite fibres
from a Hausdorff space preserves epimorphisms. -/
theorem finitePushforward_preservesEpimorphisms {E X : TopCat.{0}} [T2Space E] (f : E ⟶ X)
    (hf : IsClosedMap f) (hfin : ∀ x : X, (f ⁻¹' ({x} : Set X)).Finite) :
    (rationalSheafPushforward f).PreservesEpimorphisms := by
  constructor
  intro F G u hu
  let P := rationalSheafPushforward f
  let B := Opens.map f
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (P.map u)).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff (P.map u).hom).mpr
  intro V s x hxV
  let S : Set E := f ⁻¹' ({x} : Set X)
  let I := S
  obtain ⟨D, hD, hDD⟩ := (hfin x).t2_separation
  have hp (i : I) : i.val ∈ B.obj V := by
    change f i.val ∈ V
    exact (Set.mem_singleton_iff.mp i.property).symm ▸ hxV
  have hu' := (TopCat.Sheaf.isLocallySurjective_iff_epi u).mpr hu
  have hloc (i : I) : ∃ W : Opens E, ∃ hW : W ≤ B.obj V,
      (∃ a : F.obj.obj (op W), u.hom.app (op W) a = G.obj.map (homOfLE hW).op s) ∧ i.val ∈ W :=
    (TopCat.Presheaf.isLocallySurjective_iff u.hom).mp hu' (B.obj V) s i.val (hp i)
  choose W hW a ha using hloc
  choose b hb using a
  let C (i : I) : Opens E := ⟨D i.val, (hD i.val).2⟩ ⊓ W i
  have hiC (i : I) : i.val ∈ C i := ⟨(hD i.val).1, ha i⟩
  have hC : Pairwise fun i j : I => Disjoint (C i) (C j) := by
    intro i j hij
    rw [disjoint_iff_inf_le]
    intro y hy
    have h := hDD i.property j.property (fun he => hij (Subtype.ext he))
    exact (Set.disjoint_left.mp h) hy.1.1 hy.2.1
  let O := iSup C
  let Z : Opens X := ⟨(f '' (O : Set E)ᶜ)ᶜ, (hf _ O.isOpen.isClosed_compl).isOpen_compl⟩
  let T := Z ⊓ V
  have hxZ : x ∈ Z := by
    rintro ⟨y, hy, hxy⟩
    let i : I := ⟨y, hxy⟩
    exact hy (Opens.mem_iSup.mpr ⟨i, hiC i⟩)
  let L (i : I) : Opens E := C i ⊓ B.obj T
  have hL : iSup L = B.obj T := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
      exact hi.2
    · intro hy
      have hxO : y ∈ O := by
        by_contra hd
        exact hy.1 ⟨y, hd, rfl⟩
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxO
      exact Opens.mem_iSup.mpr ⟨i, hi, hy⟩
  let l (i : I) : L i ⟶ B.obj T := homOfLE inf_le_right
  let m (i : I) : L i ⟶ W i := homOfLE (inf_le_left.trans inf_le_right)
  let b' (i : I) := F.obj.map (m i).op (b i)
  have hcompat : TopCat.Presheaf.IsCompatible F.obj L b' := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · apply TopCat.Presheaf.section_ext F
      intro y hy
      have h : y ∈ C i ⊓ C j := ⟨hy.1.1, hy.2.1⟩
      exact ((disjoint_iff.mp (hC hij)) ▸ h : y ∈ (⊥ : Opens E)).elim
  obtain ⟨d, hd, _⟩ := F.existsUnique_gluing' L (B.obj T) l hL.ge b' hcompat
  refine ⟨T, inf_le_right, ⟨d, ?_⟩, ⟨hxZ, hxV⟩⟩
  change u.hom.app (op (B.obj T)) d = G.obj.map (B.map (homOfLE (inf_le_right : T ≤ V))).op s
  apply G.eq_of_locally_eq' L (B.obj T) l hL.ge
  intro i
  let t := B.map (homOfLE (inf_le_right : T ≤ V))
  have h := ConcreteCategory.congr_hom (u.hom.naturality (l i).op) d
  change u.hom.app (op (L i)) (F.obj.map (l i).op d) =
    G.obj.map (l i).op (u.hom.app (op (B.obj T)) d) at h
  rw [hd] at h
  calc
    _ = u.hom.app (op (L i)) (b' i) := h.symm
    _ = G.obj.map (m i).op (u.hom.app (op (W i)) (b i)) :=
      ConcreteCategory.congr_hom (u.hom.naturality (m i).op) (b i)
    _ = G.obj.map (m i).op (G.obj.map (homOfLE (hW i)).op s) := congrArg (G.obj.map (m i).op) (hb i)
    _ = G.obj.map (l i).op (G.obj.map t.op s) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
      rfl

/-- Cohomology of the actual direct image of the constant rational
sheaf under a finite closed map agrees with cohomology of the source. -/
def finitePushforward_cohomologyIso {E X : TopCat.{0}} [T2Space E] (f : E ⟶ X)
    (hf : IsClosedMap f) (hfin : ∀ x : X, (f ⁻¹' ({x} : Set X)).Finite) (n : ℤ) :
    rationalSheafCohomology X n ((rationalSheafPushforward f).obj (constantRationalSheaf E)) ≅
      rationalSheafCohomology E n (constantRationalSheaf E) := by
  let F := rationalSheafPushforward f
  let : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction Coeff f).isRightAdjoint
  let : F.PreservesEpimorphisms := finitePushforward_preservesEpimorphisms f hf hfin
  let : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels F
  let : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  let e := rightDerivedSingleTransport F (Iso.refl (F.obj (constantRationalSheaf E))) 0
  exact (rationalHypercohomology X n).mapIso e.symm ≪≫
    hypercohomology_pushforwardIso f n (constantRationalComplex E)

/-- A topological covering with finite fibres is closed. On an evenly
covered neighborhood its restriction is the projection from a compact fibre. -/
theorem finiteCover_isClosedMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}
    (hf : IsCoveringMap f) (hfin : ∀ x : X, (f ⁻¹' ({x} : Set X)).Finite) : IsClosedMap f := by
  intro C hC
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨_, U, hxU, hU, _, e, he⟩ := hf x
  let I := (f ⁻¹' ({x} : Set X))
  let : Finite I := (hfin x).to_subtype
  let C' : Set (f ⁻¹' U) := Subtype.val ⁻¹' C
  let C'' : Set U := Prod.fst '' (e '' C')
  have hClosed : IsClosed C'' := isClosedMap_fst_of_compactSpace _
    ((e.isClosed_image).mpr (hC.preimage continuous_subtype_val))
  have hEq : C'' = Subtype.val ⁻¹' (f '' C) := by
    ext y
    constructor
    · rintro ⟨q, ⟨z, hz, rfl⟩, hq⟩
      exact ⟨z.val, hz, (he z).symm.trans (congrArg Subtype.val hq)⟩
    · rintro ⟨z, hz, hy⟩
      have ht : f z ∈ U := hy.symm ▸ y.property
      let t : f ⁻¹' U := ⟨z, ht⟩
      refine ⟨e t, ⟨t, hz, rfl⟩, Subtype.ext ((he t).trans hy)⟩
  refine ⟨Subtype.val '' C''ᶜ, ?_, hU.isOpenMap_subtype_val _ hClosed.isOpen_compl, ⟨⟨x, hxU⟩, ?_, rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    change y ∈ (Subtype.val ⁻¹' (f '' C) : Set U)ᶜ
    exact hEq ▸ hy
  · have hx' : (⟨x, hxU⟩ : U) ∈ (Subtype.val ⁻¹' (f '' C) : Set U)ᶜ := hx
    exact hEq.symm ▸ hx'

/-- The degree-one finite-cover term in the curve-support argument is
ordinary cohomology of the covering space, using the native pushforward. -/
def finiteCover_cohomologyIso {E X : TopCat.{0}} [T2Space E] (f : E ⟶ X)
    (hf : IsCoveringMap f) (hfin : ∀ x : X, (f ⁻¹' ({x} : Set X)).Finite) :
    rationalSheafCohomology X 1 ((rationalSheafPushforward f).obj (constantRationalSheaf E)) ≅
      rationalSheafCohomology E 1 (constantRationalSheaf E) :=
  finitePushforward_cohomologyIso f (finiteCover_isClosedMap hf hfin) hfin 1

#print axioms finitePushforward_preservesEpimorphisms
#print axioms finitePushforward_cohomologyIso
#print axioms finiteCover_cohomologyIso

end

end Mumford.FiniteDirectImage
