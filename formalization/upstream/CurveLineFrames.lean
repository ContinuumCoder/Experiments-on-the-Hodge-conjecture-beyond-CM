import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Line frames on a scheme

The open-immersion comparison is adapted from OpenAI's
`OAI.AlgebraicGeometry.SurfaceCones.AffineExteriorSections` at
`3344da59991ed94f9ba711217b29c1d760badfa6`, under the Apache 2.0 license
included in `LICENSE.openai`. The final lemma uses Mathlib's isomorphism test
on a basis to apply the local comparison to a global section.
-/

namespace MumfordUpstream.CurveLineFrames

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {Z : Scheme.{0}}

local instance (U : Z.Opens) : CommRing (Z.ringCatSheaf.obj.obj (op U)) :=
  inferInstanceAs (CommRing (Z.sheaf.obj.obj (op U)))

def overFromSection (M : Z.Modules) (U : Z.Opens) (s : Γ(M,U)) :
    SheafOfModules.unit (Z.ringCatSheaf.over U) ⟶ M.over U :=
  (M.over U).unitHomEquiv.symm ((M.over U).val.sectionsMk
    (fun V => M.val.map V.unop.hom.op s) (by
      intro V W f
      change M.val.map f.unop.left.op (M.val.map V.unop.hom.op s) =
        M.val.map W.unop.hom.op s
      erw [← PresheafOfModules.map_comp_apply]
      congr 1))

lemma overFromSection_app (M : Z.Modules) (U V : Z.Opens) (h : V ≤ U)
    (s : Γ(M,U)) (a : Γ(Z,V)) :
    (overFromSection M U s).val.app (op (Over.mk (homOfLE h))) a =
      @HSMul.hSMul Γ(Z,V) Γ(M,V) Γ(M,V) inferInstance
        a (M.val.map (homOfLE h).op s) := rfl

lemma overFromSection_top (M : Z.Modules) (U : Z.Opens) (s : Γ(M,U)) :
    (overFromSection M U s).val.app (op (Over.mk (𝟙 U))) (1 : Γ(Z,U)) = s := by
  have h := overFromSection_app M U U le_rfl s (1 : Γ(Z,U))
  have he : (homOfLE (show U ≤ U from le_rfl)).op = 𝟙 (op U) := Subsingleton.elim _ _
  erw [he, PresheafOfModules.map_id, one_smul] at h
  exact h

universe u
lemma isIso_of_app_bijective {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules R} (f : M ⟶ N)
    (hf : ∀ U, Function.Bijective (f.val.app U)) : IsIso f := by
  let : ∀ U, IsIso (f.val.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (hf U)
  let e := PresheafOfModules.isoMk (fun U => asIso (f.val.app U))
    (fun {_ _} h => f.val.naturality h)
  have he : e.hom = f.val := rfl
  have : IsIso f.val := by rw [← he]; infer_instance
  let : IsIso ((SheafOfModules.forget R).map f) := this
  exact isIso_of_reflects_iso f (SheafOfModules.forget _)

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsOpenImmersion i] {M : Y.Modules}
local instance (U : Y.Opens) : CommRing ((Y.ringCatSheaf.obj).obj (op U)) :=
  inferInstanceAs (CommRing (Y.sheaf.obj.obj (op U)))
local instance (U : X.Opens) : CommRing ((X.ringCatSheaf.obj).obj (op U)) :=
  inferInstanceAs (CommRing (X.sheaf.obj.obj (op U)))

local instance restrictedImageModule (V : X.Opens) :
    Module Γ(Y,i ''ᵁ V) ((M.restrict i).val.obj (op V)) :=
  (M.val.obj (op (i ''ᵁ V))).isModule

def chartFrame (e : M.restrict i ≅ SheafOfModules.unit X.ringCatSheaf) :
    Γ(M,i ''ᵁ ⊤) := e.inv.val.app (op ⊤) (1 : Γ(X,⊤))

lemma chartFrame_restrict (e : M.restrict i ≅ SheafOfModules.unit X.ringCatSheaf)
    (V : X.Opens) :
    M.val.map (homOfLE (i.image_mono (show V ≤ ⊤ from le_top))).op (chartFrame i e) =
      e.inv.val.app (op V) (1 : Γ(X,V)) := by
  have h := PresheafOfModules.naturality_apply e.inv.val
    (homOfLE (show V ≤ ⊤ from le_top)).op (1 : Γ(X,⊤))
  have hm : (SheafOfModules.unit X.ringCatSheaf).val.map
      (homOfLE (show V ≤ ⊤ from le_top)).op (1 : Γ(X,⊤)) = (1 : Γ(X,V)) :=
    map_one (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom
  rw [hm] at h
  exact h.symm

lemma chartFrame_spans_bijective (e : M.restrict i ≅ SheafOfModules.unit X.ringCatSheaf)
    (V : X.Opens) :
    Function.Bijective (fun r : Γ(Y,i ''ᵁ V) =>
      @HSMul.hSMul Γ(Y,i ''ᵁ V) Γ(M,i ''ᵁ V) Γ(M,i ''ᵁ V) inferInstance
        r (M.val.map (homOfLE (i.image_mono (show V ≤ ⊤ from le_top))).op (chartFrame i e))) := by
  let F := SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.evaluation X.ringCatSheaf.obj (op V)
  let : IsIso (F.map e.inv) := (F.mapIso e).isIso_inv
  have hb : Function.Bijective (fun r : Γ(Y,i ''ᵁ V) =>
      e.inv.val.app (op V) ((i.appIso V).hom r)) :=
    (ConcreteCategory.bijective_of_isIso (F.map e.inv)).comp
      (ConcreteCategory.bijective_of_isIso (i.appIso V).hom)
  have he : (fun r : Γ(Y,i ''ᵁ V) =>
      @HSMul.hSMul Γ(Y,i ''ᵁ V) Γ(M,i ''ᵁ V) Γ(M,i ''ᵁ V) inferInstance
        r (M.val.map (homOfLE (i.image_mono (show V ≤ ⊤ from le_top))).op (chartFrame i e))) =
      (fun r => e.inv.val.app (op V) ((i.appIso V).hom r)) := by
    funext r
    rw [chartFrame_restrict]
    have hl := (e.inv.val.app (op V)).hom.map_smul ((i.appIso V).hom r) (1 : Γ(X,V))
    change e.inv.val.app (op V) (((i.appIso V).hom r : Γ(X,V)) * (1 : Γ(X,V))) =
      (i.appIso V).inv ((i.appIso V).hom r) •
        (e.inv.val.app (op V) (1 : Γ(X,V)) : Γ(M,i ''ᵁ V)) at hl
    rw [mul_one, Iso.hom_inv_id_apply] at hl
    exact hl.symm
  rw [he]
  exact hb

lemma chartFrame_on_open_bijective
    (e : M.restrict i ≅ SheafOfModules.unit X.ringCatSheaf)
    (V : Y.Opens) (hV : V ≤ i ''ᵁ ⊤) :
    Function.Bijective (fun r : Γ(Y,V) =>
      @HSMul.hSMul Γ(Y,V) Γ(M,V) Γ(M,V) inferInstance
        r (M.val.map (homOfLE hV).op (chartFrame i e))) := by
  have he : i ''ᵁ (i ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    apply inf_eq_right.mpr
    simpa only [Scheme.Hom.image_top_eq_opensRange] using hV
  have hb : ∀ h : i ''ᵁ (i ⁻¹ᵁ V) ≤ i ''ᵁ ⊤,
      Function.Bijective (fun r : Γ(Y,i ''ᵁ (i ⁻¹ᵁ V)) =>
        @HSMul.hSMul Γ(Y,i ''ᵁ (i ⁻¹ᵁ V)) Γ(M,i ''ᵁ (i ⁻¹ᵁ V)) Γ(M,i ''ᵁ (i ⁻¹ᵁ V)) inferInstance
          r (M.val.map (homOfLE h).op (chartFrame i e))) :=
    fun _ => chartFrame_spans_bijective i e (i ⁻¹ᵁ V)
  rw [he] at hb
  exact hb hV

lemma chartFrame_isIso (e : M.restrict i ≅ SheafOfModules.unit X.ringCatSheaf) :
    IsIso (overFromSection M (i ''ᵁ ⊤) (chartFrame i e)) := by
  apply isIso_of_app_bijective
  intro V
  exact chartFrame_on_open_bijective i e V.unop.left (leOfHom V.unop.hom)


/-- A global section of a module sheaf trivializes it if its restrictions
are frames on a covering family. -/
theorem unitSection_isIso_of_chartCover {X : Scheme.{0}} {M : X.Modules}
    {ι : Type} (U : ι → X.Opens) (hcover : (⨆ j, U j) = ⊤)
    (s : SheafOfModules.unit X.ringCatSheaf ⟶ M)
    (hs : ∀ j, IsIso (overFromSection M (U j) (s.val.app (op (U j)) (1 : Γ(X,U j))))) :
    IsIso s := by
  let F : X.Modules ⥤ TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
    SheafOfModules.toSheaf X.ringCatSheaf
  let B := {V : X.Opens // ∃ j, V ≤ U j}
  have hB : Opens.IsBasis (Set.range (Subtype.val : B → X.Opens)) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    have hmem : x ∈ (⨆ j, U j) := by rw [hcover]; exact Opens.mem_top x
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hmem
    exact ⟨V ⊓ U j, ⟨⟨V ⊓ U j, j, inf_le_right⟩, rfl⟩, ⟨hx,hj⟩, inf_le_left⟩
  have hlocal (W : B) : IsIso ((F.map s).hom.app (op W.val)) := by
    let V := W.val
    obtain ⟨j,hj⟩ := W.property
    let t := overFromSection M (U j) (s.val.app (op (U j)) (1 : Γ(X,U j)))
    let : IsIso t := hs j
    let T := (SheafOfModules.forget (X.ringCatSheaf.over (U j))) ⋙
      PresheafOfModules.evaluation (X.ringCatSheaf.over (U j)).obj
        (op (Over.mk (homOfLE hj)))
    let : IsIso (T.map t) := T.map_isIso t
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have he (a : Γ(X,V)) : s.val.app (op V) a =
        t.val.app (op (Over.mk (homOfLE hj))) a := by
      have hApp := overFromSection_app M (U j) V hj
        (s.val.app (op (U j)) (1 : Γ(X,U j))) a
      have hNat := PresheafOfModules.naturality_apply s.val
        (homOfLE hj).op (1 : Γ(X,U j))
      have hone : (SheafOfModules.unit X.ringCatSheaf).val.map (homOfLE hj).op
          (1 : Γ(X,U j)) = (1 : Γ(X,V)) :=
        map_one (X.presheaf.map (homOfLE hj).op).hom
      rw [hone] at hNat
      have hm := (s.val.app (op V)).hom.map_smul a (1 : Γ(X,V))
      change s.val.app (op V) (a * (1 : Γ(X,V))) = _ at hm
      rw [mul_one] at hm
      let : Module Γ(X,V) Γ(M,V) := (M.val.obj (op V)).isModule
      have hsMul := congrArg (fun b : Γ(M,V) => a • b) hNat
      exact hm.trans (hsMul.trans hApp.symm)
    have hb : Function.Bijective (fun a : Γ(X,V) =>
        t.val.app (op (Over.mk (homOfLE hj))) a) := ConcreteCategory.bijective_of_isIso (T.map t)
    exact (funext he).symm ▸ hb
  let : IsIso (F.map s) := TopCat.Sheaf.isIso_iff_isIso_basis hB hlocal
  apply isIso_of_app_bijective
  intro V
  let T := TopCat.Sheaf.forget AddCommGrpCat (TopCat.of X) ⋙
    (evaluation (X.Opens)ᵒᵖ AddCommGrpCat).obj V
  let : IsIso (T.map (F.map s)) := T.map_isIso (F.map s)
  exact ConcreteCategory.bijective_of_isIso (T.map (F.map s))

#print axioms unitSection_isIso_of_chartCover

end

end MumfordUpstream.CurveLineFrames
