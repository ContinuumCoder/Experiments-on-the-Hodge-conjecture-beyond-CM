import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Flasque

/-!
# Rational sheaf Mayer–Vietoris for two opens

The direct restriction sequence of rational section cochains for two opens
is short exact on a termwise flasque model. Its homology sequence gives a
vanishing criterion for the union in terms of the two opens and their
intersection.
-/

namespace Mumford.AffineSheafMayerVietoris

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

variable {X : TopCat.{0}}

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The intersection square for two actual opens of a space. -/
def openSquare (U V : Opens X) : Square (Opens X) where
  X₁ := U ⊓ V
  X₂ := U
  X₃ := V
  X₄ := U ⊔ V
  f₁₂ := homOfLE inf_le_left
  f₁₃ := homOfLE inf_le_right
  f₂₄ := homOfLE le_sup_left
  f₃₄ := homOfLE le_sup_right
  fac := Subsingleton.elim _ _

/-- The intersection square is a native covering square on the open site. -/
def openCover (U V : Opens X) : (Opens.grothendieckTopology X).MayerVietorisSquare := by
  let S := openSquare U V
  refine GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback S ?_ ?_
  · apply Square.IsPullback.mk
    exact PullbackCone.IsLimit.mk _
      (fun s => homOfLE (le_inf s.fst.le s.snd.le))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
      (fun _ _ _ _ => Subsingleton.elim _ _)
  · rw [Opens.mem_grothendieckTopology]
    rintro x (hx | hx)
    · exact ⟨U, S.f₂₄, Sieve.ofArrows_mk _ _ WalkingPair.left, hx⟩
    · exact ⟨V, S.f₃₄, Sieve.ofArrows_mk _ _ WalkingPair.right, hx⟩

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Sheaves (X : TopCat.{0}) := TopCat.Sheaf Coeff X

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

/-- Evaluation of a rational sheaf on the actual open. -/
abbrev sections (U : Opens X) : Sheaves X ⥤ Coeff :=
  (sheafSections (Opens.grothendieckTopology X) Coeff).obj (op U)

local instance (U : Opens X) : (sections U).Additive where

/-- Actual section cochains on an open. -/
abbrev sectionComplex (K : CochainComplex (Sheaves X) ℕ) (U : Opens X) :=
  ((sections U).mapHomologicalComplex (.up ℕ)).obj K

private def coefficientProduct (C D : CochainComplex Coeff ℕ) : CochainComplex Coeff ℕ where
  X n := ModuleCat.of ℚ (C.X n × D.X n)
  d i j := ModuleCat.ofHom ((C.d i j).hom.prodMap (D.d i j).hom)
  shape i j hij := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ConcreteCategory.congr_hom (C.shape i j hij) x.1)
      (ConcreteCategory.congr_hom (D.shape i j hij) x.2)
  d_comp_d' i j k _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ConcreteCategory.congr_hom (C.d_comp_d i j k) x.1)
      (ConcreteCategory.congr_hom (D.d_comp_d i j k) x.2)

private theorem coefficientProduct_exactAt {C D : CochainComplex Coeff ℕ} {n : ℕ}
    (hC : C.ExactAt n) (hD : D.ExactAt n) : (coefficientProduct C D).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff] at hC hD ⊢
  rw [ShortComplex.moduleCat_exact_iff] at hC hD ⊢
  rintro ⟨u, v⟩ h
  obtain ⟨x, hx⟩ := hC u (congrArg Prod.fst h)
  obtain ⟨y, hy⟩ := hD v (congrArg Prod.snd h)
  exact ⟨(x, y), Prod.ext hx hy⟩

variable (K : CochainComplex (Sheaves X) ℕ) (U V : Opens X)

private def restrictionPair : sectionComplex K (U ⊔ V) ⟶
    coefficientProduct (sectionComplex K U) (sectionComplex K V) where
  f n := ModuleCat.ofHom (((K.X n).obj.map (homOfLE le_sup_left).op).hom.prod
    ((K.X n).obj.map (homOfLE le_sup_right).op).hom)
  comm' i j _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext
      (ConcreteCategory.congr_hom ((K.d i j).hom.naturality (homOfLE le_sup_left).op) x)
      (ConcreteCategory.congr_hom ((K.d i j).hom.naturality (homOfLE le_sup_right).op) x)

private def restrictionDifference :
    coefficientProduct (sectionComplex K U) (sectionComplex K V) ⟶ sectionComplex K (U ⊓ V) where
  f n := ModuleCat.ofHom ((((K.X n).obj.map (homOfLE inf_le_left).op).hom.comp (LinearMap.fst ℚ _ _)) -
    (((K.X n).obj.map (homOfLE inf_le_right).op).hom.comp (LinearMap.snd ℚ _ _)))
  comm' i j _ := by
    apply ConcreteCategory.hom_ext
    intro x
    symm
    change (K.X j).obj.map (homOfLE inf_le_left).op ((K.d i j).hom.app (op U) x.1) -
        (K.X j).obj.map (homOfLE inf_le_right).op ((K.d i j).hom.app (op V) x.2) =
      (K.d i j).hom.app (op (U ⊓ V))
        ((K.X i).obj.map (homOfLE inf_le_left).op x.1 - (K.X i).obj.map (homOfLE inf_le_right).op x.2)
    rw [map_sub]
    exact congrArg₂ (· - ·)
      (ConcreteCategory.congr_hom ((K.d i j).hom.naturality (homOfLE inf_le_left).op) x.1).symm
      (ConcreteCategory.congr_hom ((K.d i j).hom.naturality (homOfLE inf_le_right).op) x.2).symm

/-- Restriction to two opens, followed by the difference of the restrictions
to their intersection. -/
def sectionSequence : ShortComplex (CochainComplex Coeff ℕ) :=
  ShortComplex.mk (restrictionPair K U V) (restrictionDifference K U V) (by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change ((K.X n).obj.map (homOfLE inf_le_left).op)
        ((K.X n).obj.map (homOfLE le_sup_left).op x) -
      ((K.X n).obj.map (homOfLE inf_le_right).op)
        ((K.X n).obj.map (homOfLE le_sup_right).op x) = 0
    rw [sub_eq_zero]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congrArg (fun k => (K.X n).obj.map k x) (Subsingleton.elim _ _))

/-- The genuine two-open sequence is short exact degree by degree for a
flasque sheaf complex. -/
theorem sectionSequence_shortExact (hK : ∀ n, TopCat.Sheaf.IsFlasque (K.X n)) :
    (sectionSequence K U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F := K.X n
  have hglue := (openCover U V).sheafCondition_of_sheaf (F := (sheafCompose
    (Opens.grothendieckTopology X) (forget Coeff)).obj F)
  apply ModuleCat.shortComplex_shortExact
  · rintro ⟨x, y⟩
    constructor
    · intro h
      have he : F.obj.map (homOfLE inf_le_left).op x =
          F.obj.map (homOfLE inf_le_right).op y := sub_eq_zero.mp h
      refine ⟨hglue.glue x y he, ?_⟩
      exact Prod.ext (hglue.map_f₂₄_op_glue x y he) (hglue.map_f₃₄_op_glue x y he)
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact ConcreteCategory.congr_hom ((sectionSequence K U V).map
        (HomologicalComplex.eval _ (.up ℕ) n)).zero z
  · intro x y hxy
    exact hglue.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  · intro z
    let : TopCat.Sheaf.IsFlasque F := hK n
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (F.obj.map
      (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op)).mp inferInstance z
    refine ⟨(x, 0), ?_⟩
    change F.obj.map (homOfLE inf_le_left).op x - F.obj.map (homOfLE inf_le_right).op 0 = z
    simpa using hx

/-- The actual Mayer–Vietoris boundary forces degree (n+1) on the union to
vanish if degree (n) vanishes on the intersection and degree (n+1)
vanishes on both opens. -/
theorem sectionComplex_union_exactAt_succ (hK : ∀ n, TopCat.Sheaf.IsFlasque (K.X n))
    (n : ℕ) (hU : (sectionComplex K U).ExactAt (n + 1))
    (hV : (sectionComplex K V).ExactAt (n + 1))
    (hUV : (sectionComplex K (U ⊓ V)).ExactAt n) : (sectionComplex K (U ⊔ V)).ExactAt (n + 1) := by
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact ((sectionSequence_shortExact K U V hK).homology_exact₁ n (n + 1) (by simp)).isZero_X₂
    (hUV.isZero_homology.eq_of_src _ _) ((coefficientProduct_exactAt hU hV).isZero_homology.eq_of_tgt _ _)

/-- Exactness on each of a disjoint family of opens gives exactness on its
union. The primitive is formed by gluing the actual local primitives. -/
theorem sectionComplex_disjointUnion_exactAt {ι : Type} (W : ι → Opens X)
    (hW : Pairwise fun i j => Disjoint (W i) (W j)) (n : ℕ)
    (h : ∀ i, (sectionComplex K (W i)).ExactAt n) : (sectionComplex K (iSup W)).ExactAt n := by
  classical
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
  intro z hz
  let F := K.X ((ComplexShape.up ℕ).prev n)
  let G := K.X n
  let D := (K.d ((ComplexShape.up ℕ).prev n) n).hom
  let δ := (K.d n ((ComplexShape.up ℕ).next n)).hom
  let r (i : ι) : W i ⟶ iSup W := homOfLE (le_iSup W i)
  have hloc (i : ι) : ∃ y : F.1.obj (op (W i)), D.app (op (W i)) y = G.1.map (r i).op z := by
    have hi := (ShortComplex.moduleCat_exact_iff _).mp ((HomologicalComplex.exactAt_iff _ _).mp (h i))
    apply hi
    change δ.app (op (W i)) (G.1.map (r i).op z) = 0
    exact (ConcreteCategory.congr_hom (δ.naturality (r i).op) z).trans (by
      change (K.X ((ComplexShape.up ℕ).next n)).1.map (r i).op (δ.app (op (iSup W)) z) = 0
      change δ.app (op (iSup W)) z = 0 at hz
      simp only [hz, map_zero])
  choose y hy using hloc
  have hcompat : TopCat.Presheaf.IsCompatible F.1 W y := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · apply TopCat.Presheaf.section_ext F
      intro p hp
      have hbot : W i ⊓ W j = ⊥ := disjoint_iff.mp (hW hij)
      have he : p ∈ (⊥ : Opens X) := hbot ▸ hp
      exact he.elim
  obtain ⟨a, ha, _⟩ := F.existsUnique_gluing' W (iSup W) r le_rfl y hcompat
  refine ⟨a, ?_⟩
  change D.app (op (iSup W)) a = z
  apply G.eq_of_locally_eq W
  intro i
  have w : D.app (op (W i)) (F.1.map (r i).op a) = G.1.map (r i).op (D.app (op (iSup W)) a) :=
    ConcreteCategory.congr_hom (D.naturality (r i).op) a
  rw [ha] at w
  exact w.symm.trans (hy i)

#print axioms sectionSequence_shortExact
#print axioms sectionComplex_union_exactAt_succ
#print axioms sectionComplex_disjointUnion_exactAt

end

end Mumford.AffineSheafMayerVietoris
