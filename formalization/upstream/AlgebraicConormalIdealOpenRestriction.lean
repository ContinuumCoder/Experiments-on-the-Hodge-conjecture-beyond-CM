import MumfordUpstream.AlgebraicConormalModuleSheaf
import MumfordUpstream.ModuleSheafificationOpenRestriction
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The conormal ideal on the structure-ring presheaf commutes with
open restriction, including opens that are not affine. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (Z : Over complexBase) {E Y E' : Scheme.{0}}
  (c : E ⟶ Z.left) (f : Y ⟶ Z.left) [IsOpenImmersion f]
  (c' : E' ⟶ Y) (u : E' ⟶ E) (H : IsPullback c' u f c)

include H in
/-- This is the section-kernel comparison for the Cartesian scheme
square, without imposing affineness on the open of the smaller scheme. -/
theorem conormalIdeal_openRestriction (U : Y.Opens) :
    conormalIdeal (Over.mk (f ≫ Z.hom)) c' (op U) =
      (conormalIdeal Z c (op (f ''ᵁ U))).comap (f.appIso U).inv.hom := by
  let : IsOpenImmersion u := MorphismProperty.of_isPullback H inferInstance
  have hImage : u ''ᵁ c' ⁻¹ᵁ U = c ⁻¹ᵁ f ''ᵁ U :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H U
  let e : Γ(E, c ⁻¹ᵁ f ''ᵁ U) ≅ Γ(E', c' ⁻¹ᵁ U) :=
    E.presheaf.mapIso (eqToIso hImage).op ≪≫ u.appIso _
  have hApp : (f.appIso U).inv ≫ c.app _ = c'.app U ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp only [Scheme.Hom.app_eq_appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
      eqToHom_op, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, e, Scheme.Hom.appLE_comp_appLE, H.w]
  ext a
  change c'.app U a = 0 ↔ c.app (f ''ᵁ U) ((f.appIso U).inv a) = 0
  have ha := ConcreteCategory.congr_hom hApp a
  change c.app (f ''ᵁ U) ((f.appIso U).inv a) = e.inv (c'.app U a) at ha
  rw [ha]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso e.inv).injective).symm

include H in
private def openConormalIdealEquiv (U : Y.Opensᵒᵖ) :
    ((openPresheafModulesRestrict f).obj (conormalIdealPresheaf Z c)).obj U ≃ₗ[Γ(Y,U.unop)]
      (conormalIdealPresheaf (Over.mk (f ≫ Z.hom)) c').obj U := by
  let e := (f.appIso U.unop).commRingCatIsoToRingEquiv
  let I := conormalIdeal Z c (op (f ''ᵁ U.unop))
  let J := conormalIdeal (Over.mk (f ≫ Z.hom)) c' U
  have hJ : J = I.comap e.symm := conormalIdeal_openRestriction Z c f c' u H U.unop
  let F (a : I) : J := ⟨e a.val,hJ.symm ▸ (show e a.val ∈ I.comap e.symm by
    simpa only [Ideal.mem_comap, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] using a.property)⟩
  let G (b : J) : I := ⟨e.symm b.val, by
    change b.val ∈ I.comap e.symm
    rw [← hJ]
    exact b.property⟩
  refine { toFun := F
           invFun := G
           left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
           right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val)
           map_add' := fun a b => Subtype.ext (map_add e a.val b.val)
           map_smul' := ?_ }
  intro a w
  apply Subtype.ext
  change I at w
  change e (e.symm a * w.val) = a * e w.val
  rw [map_mul, e.apply_symm_apply]

include H in
/-- The actual ideals on the raw presheaves restrict along the
coordinate-ring open immersion maps. -/
def conormalIdealPresheafOpenRestrictionIso :
    (openPresheafModulesRestrict f).obj (conormalIdealPresheaf Z c) ≅
      conormalIdealPresheaf (Over.mk (f ≫ Z.hom)) c' :=
  PresheafOfModules.isoMk (fun U => (openConormalIdealEquiv Z c f c' u H U).toModuleIso) (by
    intro U V i
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change conormalIdeal Z c (op (f ''ᵁ U.unop)) at a
    change (f.appIso V.unop).hom (Z.left.presheaf.map (f.opensFunctor.op.map i) a.val) =
      Y.presheaf.map i ((f.appIso U.unop).hom a.val)
    exact ConcreteCategory.congr_hom (f.appIso_hom_naturality i) a.val)

#print axioms conormalIdeal_openRestriction
#print axioms conormalIdealPresheafOpenRestrictionIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
