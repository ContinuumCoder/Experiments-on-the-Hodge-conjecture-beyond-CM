import MumfordUpstream.CanonicalPoleGluing

/-! A linear isomorphism of sheaves can be specified by compatible
linear isomorphisms on the opens contained in a fixed cover. -/

namespace MumfordUpstream.SheafLinearEquivFromCover

open CategoryTheory TopologicalSpace Opposite Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

abbrev Presheaf (X : TopCat.{0}) := (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℂ
abbrev Sections {X : TopCat.{0}} (P : Presheaf X) (W : Opens X) := P.obj (op W)

def restrict {X : TopCat.{0}} (P : Presheaf X) {W V : Opens X} (h : V ≤ W) :
    Sections P W →ₗ[ℂ] Sections P V := (P.map (homOfLE h).op).hom

theorem restrict_comp {X : TopCat.{0}} (P : Presheaf X) {W V U : Opens X}
    (h : V ≤ W) (g : U ≤ V) (s : Sections P W) :
    restrict P g (restrict P h s) = restrict P (g.trans h) s := by
  change (P.map (homOfLE g).op) ((P.map (homOfLE h).op) s) = (P.map (homOfLE (g.trans h)).op) s
  rw [← ConcreteCategory.comp_apply,← P.map_comp]
  rfl

private theorem existsUnique_restrict_of_cover {X : TopCat.{0}} (P : Presheaf X)
    (hP : TopCat.Presheaf.IsSheaf (X := X) P) {ι : Type} {W : Opens X} (U : ι → Opens X)
    (hU : ∀ i, U i ≤ W) (hcover : iSup U = W) (s : ∀ i, Sections P (U i))
    (hs : ∀ i j, restrict P (V := U i ⊓ U j) inf_le_left (s i) =
      restrict P (V := U i ⊓ U j) inf_le_right (s j)) :
    ∃! t : Sections P W, ∀ i, restrict P (hU i) t = s i := by
  subst W
  exact (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := X) P).mp hP U s hs

variable {X : TopCat.{0}} {ι : Type} (C : ι → Opens X) (hC : iSup C = ⊤)
  (P Q : Presheaf X)

private abbrev U (W : Opens X) (i : ι) := W ⊓ C i

include hC in
private theorem cover (W : Opens X) : iSup (U C W) = W := by
  ext x
  simp only [U,Opens.coe_iSup,Opens.coe_inf,mem_iUnion,mem_inter_iff]
  refine ⟨fun ⟨i,hi,_⟩ => hi,fun hx => ?_⟩
  have hc : x ∈ ⋃ i, (C i : Set X) := by rw [← Opens.coe_iSup,hC]; trivial
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  exact ⟨i,hx,hi⟩

variable (L : ∀ i W, W ≤ C i → Sections P W ≃ₗ[ℂ] Sections Q W)
  (hn : ∀ i (W V : Opens X) (hw : W ≤ C i) (h : V ≤ W) (s : Sections P W),
    restrict Q h (L i W hw s) = L i V (h.trans hw) (restrict P h s))
  (ha : ∀ i j (W : Opens X) (hi : W ≤ C i) (hj : W ≤ C j) (s : Sections P W), L i W hi s = L j W hj s)

private def family (W : Opens X) (s : Sections P W) (i : ι) : Sections Q (U C W i) :=
  L i (U C W i) inf_le_right (restrict P inf_le_left s)

include hn ha in
private theorem family_compatible (W : Opens X) (s : Sections P W) (i j : ι) :
    restrict Q (V := U C W i ⊓ U C W j) inf_le_left (family C P Q L W s i) =
      restrict Q (V := U C W i ⊓ U C W j) inf_le_right (family C P Q L W s j) := by
  unfold family
  rw [hn,hn,restrict_comp,restrict_comp]
  apply ha

variable (hQ : TopCat.Presheaf.IsSheaf (X := X) Q)

private def glued (W : Opens X) (s : Sections P W) : Sections Q W :=
  (existsUnique_restrict_of_cover Q hQ (U C W) (fun _ => inf_le_left) (cover C hC W)
    (family C P Q L W s) (family_compatible C P Q L hn ha W s)).exists.choose

private theorem glued_restrict (W : Opens X) (s : Sections P W) (i : ι) :
    restrict Q (V := U C W i) inf_le_left (glued C hC P Q L hn ha hQ W s) = family C P Q L W s i :=
  (existsUnique_restrict_of_cover Q hQ (U C W) (fun _ => inf_le_left) (cover C hC W)
    (family C P Q L W s) (family_compatible C P Q L hn ha W s)).exists.choose_spec i

include hC hQ in
private theorem eq_of_cover (W : Opens X) (s t : Sections Q W)
    (h : ∀ i, restrict Q (V := U C W i) inf_le_left s = restrict Q (V := U C W i) inf_le_left t) : s = t := by
  have hc (i j : ι) :
      restrict Q (V := U C W i ⊓ U C W j) inf_le_left (restrict Q (V := U C W i) inf_le_left t) =
      restrict Q (V := U C W i ⊓ U C W j) inf_le_right (restrict Q (V := U C W j) inf_le_left t) := by
    rw [restrict_comp,restrict_comp]
  have H := existsUnique_restrict_of_cover Q hQ (U C W) (fun _ => inf_le_left) (cover C hC W)
    (fun i => restrict Q (V := U C W i) inf_le_left t) hc
  exact H.unique h (fun _ => rfl)

private def gluedLinear (W : Opens X) : Sections P W →ₗ[ℂ] Sections Q W where
  toFun := glued C hC P Q L hn ha hQ W
  map_add' s t := by
    apply eq_of_cover C hC Q hQ W
    intro i
    rw [map_add,glued_restrict,glued_restrict,glued_restrict]
    unfold family
    rw [map_add,map_add]
  map_smul' a s := by
    apply eq_of_cover C hC Q hQ W
    intro i
    change restrict Q (V := U C W i) inf_le_left (glued C hC P Q L hn ha hQ W (a • s)) =
      restrict Q (V := U C W i) inf_le_left (a • glued C hC P Q L hn ha hQ W s)
    rw [map_smul,glued_restrict,glued_restrict]
    unfold family
    rw [map_smul,map_smul]

private theorem glued_natural {W V : Opens X} (h : V ≤ W) (s : Sections P W) :
    restrict Q h (glued C hC P Q L hn ha hQ W s) = glued C hC P Q L hn ha hQ V (restrict P h s) := by
  apply eq_of_cover C hC Q hQ V
  intro i
  let g : U C V i ≤ U C W i := inf_le_inf_right _ h
  rw [restrict_comp,← restrict_comp Q (show U C W i ≤ W from inf_le_left) g,glued_restrict,glued_restrict]
  unfold family
  rw [hn,restrict_comp,restrict_comp]

private def inverseLocal (i : ι) (W : Opens X) (h : W ≤ C i) : Sections Q W ≃ₗ[ℂ] Sections P W :=
  (L i W h).symm

include hn in
private theorem inverseLocal_natural (i : ι) (W V : Opens X) (hw : W ≤ C i) (h : V ≤ W) (s : Sections Q W) :
    restrict P h (inverseLocal C P Q L i W hw s) = inverseLocal C P Q L i V (h.trans hw) (restrict Q h s) := by
  apply (L i V (h.trans hw)).injective
  unfold inverseLocal
  rw [LinearEquiv.apply_symm_apply,← hn i W V hw h,LinearEquiv.apply_symm_apply]

include ha in
private theorem inverseLocal_agree (i j : ι) (W : Opens X) (hi : W ≤ C i) (hj : W ≤ C j) (s : Sections Q W) :
    inverseLocal C P Q L i W hi s = inverseLocal C P Q L j W hj s := by
  apply (L i W hi).injective
  unfold inverseLocal
  nth_rw 2 [ha i j W hi hj]
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- Glue local linear isomorphisms that respect both restriction and the
choice of member of the cover. -/
def presheafIso (hP : TopCat.Presheaf.IsSheaf (X := X) P) : P ≅ Q := by
  let b := glued C hC Q P (inverseLocal C P Q L) (inverseLocal_natural C P Q L hn)
    (inverseLocal_agree C P Q L ha) hP
  have hLeft (W : Opens X) (s : Sections P W) : b W (glued C hC P Q L hn ha hQ W s) = s := by
    apply eq_of_cover C hC P hP W
    intro i
    unfold b
    rw [glued_restrict]
    unfold family
    rw [glued_restrict]
    unfold family inverseLocal
    rw [LinearEquiv.symm_apply_apply]
  have hRight (W : Opens X) (s : Sections Q W) : glued C hC P Q L hn ha hQ W (b W s) = s := by
    apply eq_of_cover C hC Q hQ W
    intro i
    rw [glued_restrict]
    unfold family b
    rw [glued_restrict]
    unfold family inverseLocal
    rw [LinearEquiv.apply_symm_apply]
  let e (W : Opens X) : Sections P W ≃ₗ[ℂ] Sections Q W := LinearEquiv.ofBijective
    (gluedLinear C hC P Q L hn ha hQ W) ⟨Function.LeftInverse.injective (hLeft W),Function.RightInverse.surjective (hRight W)⟩
  refine NatIso.ofComponents (fun W => (e W.unop).toModuleIso) ?_
  intro W V f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact (glued_natural C hC P Q L hn ha hQ (leOfHom f.unop) s).symm

#print axioms presheafIso

end
end MumfordUpstream.SheafLinearEquivFromCover
