import MumfordUpstream.ModuleOpenMapIso

/-! Sectionwise criteria for an open comparison and the Hartogs
cancellation step in the category of module sheaves. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X : Scheme.{0}} {M N : X.Modules} (D : X.Opens) (f : M ⟶ N)

theorem moduleMap_restrict_isIso_of_apps
    (h : ∀ U : X.Opens, U ≤ D → Function.Bijective (f.val.app (op U))) :
    IsIso ((Scheme.Modules.restrictFunctor D.ι).map f) := by
  let g := (Scheme.Modules.restrictFunctor D.ι).map f
  have (V : D.toScheme.Opensᵒᵖ) : IsIso (g.val.app V) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact h (D.ι ''ᵁ V.unop) ((D.ι.image_le_opensRange V.unop).trans_eq D.opensRange_ι)
  let e := PresheafOfModules.isoMk (fun U => asIso (g.val.app U)) (by
    intro U V i
    exact g.val.naturality i)
  let i := (SheafOfModules.fullyFaithfulForget D.toScheme.ringCatSheaf).preimageIso
    (X := (Scheme.Modules.restrictFunctor D.ι).obj M)
    (Y := (Scheme.Modules.restrictFunctor D.ι).obj N) e
  exact i.isIso_hom

theorem moduleMap_app_bijective_of_restrict_isIso
    [IsIso ((Scheme.Modules.restrictFunctor D.ι).map f)] (U : X.Opens) (hU : U ≤ D) :
    Function.Bijective (f.val.app (op U)) := by
  let g := (Scheme.Modules.restrictFunctor D.ι).map f
  let V := D.ι ⁻¹ᵁ U
  have he : D.ι ''ᵁ V = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hU]
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation D.toScheme.ringCatSheaf (op V)).map g)
  change Function.Bijective (f.val.app (op (D.ι ''ᵁ V))) at hb
  rwa [he] at hb

/-- An isomorphism on an inverse-image open induces an isomorphism
of the corresponding restricted pushforward maps. -/
theorem modulePushforwardMap_restrict_isIso {A B : Scheme.{0}} (p : A ⟶ B)
    (V : B.Opens) {P Q : A.Modules} (g : P ⟶ Q)
    [IsIso ((Scheme.Modules.restrictFunctor (p ⁻¹ᵁ V).ι).map g)] :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map ((Scheme.Modules.pushforward p).map g)) := by
  apply moduleMap_restrict_isIso_of_apps
  intro W hW
  change Function.Bijective (g.val.app (op (p ⁻¹ᵁ W)))
  exact moduleMap_app_bijective_of_restrict_isIso (p ⁻¹ᵁ V) g _ (p.preimage_mono hW)

theorem moduleRestrict_unit_application_bijective_iff (P : X.Modules) (U : X.Opens) :
    Function.Bijective (((Scheme.Modules.restrictAdjunction D.ι).unit.app P).app U) ↔
      Function.Bijective (P.val.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op) := by
  let D₁ := D.ι ''ᵁ (D.ι ⁻¹ᵁ U)
  have hD₁ : D₁ = D ⊓ U := by
    change D.ι ''ᵁ (D.ι ⁻¹ᵁ U) = _
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  let e := P.presheaf.mapIso (eqToIso hD₁.symm).op
  let a := ((Scheme.Modules.restrictAdjunction D.ι).unit.app P).app U
  have he : a ≫ e.hom = P.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op := by
    change ((Scheme.Modules.restrictAdjunction D.ι).unit.app P).app U ≫ e.hom = _
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    change P.presheaf.map (homOfLE (D.ι.image_preimage_le U)).op ≫
      P.presheaf.map (eqToHom hD₁.symm).op = _
    rw [← Functor.map_comp]
    congr 1
  have hb := ConcreteCategory.bijective_of_isIso e.hom
  change Function.Bijective a ↔ Function.Bijective (P.presheaf.map
    (homOfLE (inf_le_right : D ⊓ U ≤ U)).op)
  rw [← he]
  constructor
  · intro ha
    exact hb.comp ha
  · intro ha
    refine ⟨fun x y hxy => ha.injective (congrArg e.hom hxy), fun z => ?_⟩
    obtain ⟨x, hx⟩ := ha.surjective (e.hom z)
    exact ⟨x, hb.injective hx⟩

/-- A pushforward restriction unit is monic if restrictions to the
chosen open are injective on sections over every open. -/
theorem moduleRestrict_unit_mono_of_sections (P : X.Modules)
    (h : ∀ U : X.Opens, Function.Injective (P.val.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op)) :
    Mono ((Scheme.Modules.restrictAdjunction D.ι).unit.app P) := by
  let η := (Scheme.Modules.restrictAdjunction D.ι).unit.app P
  have hh (U : X.Opens) : Function.Injective (η.app U) := by
    let D₁ := D.ι ''ᵁ (D.ι ⁻¹ᵁ U)
    have hD₁ : D₁ = D ⊓ U := by
      change D.ι ''ᵁ (D.ι ⁻¹ᵁ U) = _
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    let e := P.presheaf.mapIso (eqToIso hD₁.symm).op
    have he : η.app U ≫ e.hom = P.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op := by
      change ((Scheme.Modules.restrictAdjunction D.ι).unit.app P).app U ≫ e.hom = _
      rw [Scheme.Modules.restrictAdjunction_unit_app_app]
      change P.presheaf.map (homOfLE (D.ι.image_preimage_le U)).op ≫
        P.presheaf.map (eqToHom hD₁.symm).op = _
      rw [← Functor.map_comp]
      congr 1
    intro x y hxy
    apply h U
    change P.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op x =
      P.presheaf.map (homOfLE (inf_le_right : D ⊓ U ≤ U)).op y
    rw [← he]
    exact congrArg e.hom hxy
  constructor
  intro P' a b hab
  ext U : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply hh U
  exact congrArg (fun k => k.app U x) hab

/-- Hartogs extension on the source and uniqueness on the target
extend an isomorphism of restrictions across the missing locus. -/
theorem moduleMap_isIso_of_restrict_isIso_of_hartogs
    [IsIso ((Scheme.Modules.restrictFunctor D.ι).map f)]
    [IsIso ((Scheme.Modules.restrictAdjunction D.ι).unit.app M)]
    [Mono ((Scheme.Modules.restrictAdjunction D.ι).unit.app N)] : IsIso f := by
  let adj := Scheme.Modules.restrictAdjunction D.ι
  let η := adj.unit.app N
  have hc : IsIso (f ≫ η) := by
    have hn : f ≫ η = adj.unit.app M ≫
        ((Scheme.Modules.restrictFunctor D.ι) ⋙ (Scheme.Modules.pushforward D.ι)).map f :=
      adj.unit.naturality f
    rw [hn]
    change IsIso (((Scheme.Modules.restrictAdjunction D.ι).unit.app M) ≫
      (Scheme.Modules.pushforward D.ι).map ((Scheme.Modules.restrictFunctor D.ι).map f))
    infer_instance
  let g := η ≫ inv (f ≫ η)
  have hfg : f ≫ g = 𝟙 M := by simp [g, ← Category.assoc]
  have hgf : g ≫ f = 𝟙 N := by
    apply (cancel_mono η).mp
    simp [g, Category.assoc]
  exact ⟨g, hfg, hgf⟩

#print axioms moduleMap_restrict_isIso_of_apps
#print axioms moduleMap_app_bijective_of_restrict_isIso
#print axioms moduleRestrict_unit_mono_of_sections
#print axioms moduleMap_isIso_of_restrict_isIso_of_hartogs

end
end MumfordUpstream
