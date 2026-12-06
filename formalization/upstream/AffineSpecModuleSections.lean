import MumfordUpstream.ModuleOpenHartogsTransport
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Global sections of a module pulled back to the spectrum of an
affine open have the coefficient ring of that affine open. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V)

private abbrev A := Γ(X,V)
private abbrev S := Spec (A (V := V))
private abbrev t := hV.fromSpec

theorem fromSpec_image_top : (t hV) ''ᵁ (⊤ : (S (V := V)).Opens) = V := by
  suffices hi : (t hV) ''ᵁ (⊤ : (S (V := V)).Opens) = (t hV).opensRange by
    exact hi.trans hV.opensRange_fromSpec
  ext x
  constructor
  · rintro ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, rfl⟩

private def δ := X.presheaf.map (eqToHom (fromSpec_image_top hV).symm).op

private theorem fromSpec_appLE_top :
    (t hV).appLE V ⊤ hV.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso A).inv := by
  rw [Scheme.Hom.appLE,hV.fromSpec_app_self,Category.assoc,← Functor.map_comp]
  simp

private theorem fromSpec_scalar (r : A (V := V)) :
    δ hV (((t hV).appIso ⊤).inv ((Scheme.ΓSpecIso A).inv r)) = r := by
  let e := X.presheaf.mapIso (eqToIso (fromSpec_image_top hV).symm).op
  have h := Scheme.Hom.appLE_appIso_inv (t hV) (V := ⊤) hV.fromSpec_preimage_self.ge
  rw [fromSpec_appLE_top hV] at h
  have he : (Scheme.ΓSpecIso A).inv ≫ ((t hV).appIso ⊤).inv = e.inv := by
    refine h.trans ?_
    change X.presheaf.map (homOfLE _).op = X.presheaf.map (eqToHom (fromSpec_image_top hV)).op
    congr 1
  change e.hom (((Scheme.ΓSpecIso A).inv ≫ ((t hV).appIso ⊤).inv) r) = r
  rw [he]
  exact e.inv_hom_id_apply r

def fromSpecModuleSectionsEquiv (M : X.Modules) :
    (moduleSpecΓFunctor (R := Γ(X,V))).obj (M.restrict (t hV)) ≃ₗ[Γ(X,V)] Γ(M,V) := by
  let i := M.restrictAppIso (t hV) ⊤
  let p := (eqToHom (fromSpec_image_top hV).symm).op
  let e := i ≪≫ M.presheaf.mapIso (eqToIso (fromSpec_image_top hV).symm).op
  refine { __ := e.addCommGroupIsoToAddEquiv, map_smul' := ?_ }
  intro r x
  let x₀ : Γ(M.restrict (t hV),⊤) := x
  change M.presheaf.map p (i.hom ((S (V := V)).presheaf.map (𝟙 (op ⊤))
    ((Scheme.ΓSpecIso A).inv r) • x₀)) = r • M.presheaf.map p (i.hom x₀)
  rw [(S (V := V)).presheaf.map_id,ConcreteCategory.id_apply]
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply,Scheme.Modules.map_smul]
  exact congrArg (fun z : A (V := V) => z • M.presheaf.map p (i.hom x₀)) (fromSpec_scalar hV r)

theorem fromSpec_hartogs_of_open (D : X.Opens)
    (H : Function.Bijective (X.presheaf.map (homOfLE (inf_le_right : D ⊓ V ≤ V)).op)) :
    let B := (t hV) ⁻¹ᵁ D
    ∀ b : Γ(S,B), ∃! a : Γ(S,⊤), S.presheaf.map B.leTop.op a = b := by
  dsimp only
  let f := t hV
  let B := f ⁻¹ᵁ D
  have hB : f ''ᵁ B = D ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,hV.opensRange_fromSpec,inf_comm]
  let η := X.presheaf.mapIso (eqToIso (fromSpec_image_top hV)).op ≪≫ f.appIso ⊤
  let ε := X.presheaf.mapIso (eqToIso hB).op ≪≫ f.appIso B
  let r := X.presheaf.map (homOfLE (inf_le_right : D ⊓ V ≤ V)).op
  let s := S.presheaf.map B.leTop.op
  have h : η.hom ≫ s = r ≫ ε.hom := by
    dsimp only [η,ε,Iso.trans_hom]
    rw [Category.assoc,← Scheme.Hom.appIso_hom_naturality]
    change X.presheaf.map (eqToHom (fromSpec_image_top hV)).op ≫
      X.presheaf.map ((f.opensFunctor.op).map B.leTop.op) ≫ (f.appIso B).hom =
      X.presheaf.map (homOfLE (inf_le_right : D ⊓ V ≤ V)).op ≫
        X.presheaf.map (eqToHom hB).op ≫ (f.appIso B).hom
    rw [← Functor.map_comp_assoc,← Functor.map_comp_assoc]
    congr 2
  have hS : Function.Bijective s := by
    have h₀ : Function.Bijective (η.hom ≫ s) := by
      rw [h]
      exact (ConcreteCategory.bijective_of_isIso ε.hom).comp H
    have hη := ConcreteCategory.bijective_of_isIso η.hom
    constructor
    · intro b b' hb
      obtain ⟨a,rfl⟩ := hη.surjective b
      obtain ⟨a',rfl⟩ := hη.surjective b'
      exact congrArg η.hom (h₀.injective hb)
    · intro b
      obtain ⟨a,ha⟩ := h₀.surjective b
      exact ⟨η.hom a,ha⟩
  intro b
  obtain ⟨a,ha⟩ := hS.surjective b
  exact ⟨a,ha,fun c hc => hS.injective (hc.trans ha.symm)⟩

theorem fromSpec_moduleRestriction_bijective_of_hartogs (D : X.Opens) (M : X.Modules)
    (H : ∀ b : Γ(M.restrict (t hV),(t hV) ⁻¹ᵁ D), ∃! a : Γ(M.restrict (t hV),⊤),
      (M.restrict (t hV)).val.map ((t hV) ⁻¹ᵁ D).leTop.op a = b) :
    Function.Bijective (M.val.map (homOfLE (inf_le_right : D ⊓ V ≤ V)).op) := by
  let B := (t hV) ⁻¹ᵁ D
  have h₀ : Function.Bijective ((M.restrict (t hV)).val.map B.leTop.op) := by
    constructor
    · intro a b hab
      obtain ⟨c,_,hc⟩ := H ((M.restrict (t hV)).val.map B.leTop.op b)
      exact (hc a hab).trans (hc b rfl).symm
    · intro b
      exact (H b).exists
  have hB : B ⊓ (⊤ : S.Opens) = B := inf_top_eq B
  have hb : Function.Bijective ((M.restrict (t hV)).val.map
      (homOfLE (inf_le_right : B ⊓ (⊤ : S.Opens) ≤ ⊤)).op) := by
    have hF : (M.restrict (t hV)).presheaf.map
        (homOfLE (inf_le_right : B ⊓ (⊤ : S.Opens) ≤ ⊤)).op =
        (M.restrict (t hV)).presheaf.map B.leTop.op ≫
          (M.restrict (t hV)).presheaf.map (eqToHom hB).op := by
      rw [← Functor.map_comp]
      congr 1
    change Function.Bijective ((M.restrict (t hV)).presheaf.map
      (homOfLE (inf_le_right : B ⊓ (⊤ : S.Opens) ≤ ⊤)).op)
    rw [hF]
    exact (ConcreteCategory.bijective_of_isIso ((M.restrict (t hV)).presheaf.map (eqToHom hB).op)).comp h₀
  have h := moduleRestriction_bijective_of_openImage (t hV) D M ⊤ hb
  rwa [fromSpec_image_top hV] at h

#print axioms fromSpecModuleSectionsEquiv
#print axioms fromSpec_hartogs_of_open
#print axioms fromSpec_moduleRestriction_bijective_of_hartogs

end
end MumfordUpstream
