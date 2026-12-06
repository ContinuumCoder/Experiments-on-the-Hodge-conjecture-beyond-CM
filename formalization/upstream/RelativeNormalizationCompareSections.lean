import Mathlib.AlgebraicGeometry.Normalization

/-! Comparison of relative normalizations via integrally closed section rings. -/

namespace MumfordUpstream.FiniteCoverCompactification

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

private theorem appLE_eq_of_hom_eq {X Y : Scheme.{0}} {a b : X ⟶ Y}
    (eq : a = b) (U : Y.Opens) (V : X.Opens) (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
    a.appLE U V ha = b.appLE U V hb := by
  subst b
  rfl

/-- Integral closures agree in a tower when the intermediate ring is integrally
closed in the top ring. -/
private theorem integralClosureTower_exists {A B C : Type} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (h : IsIntegrallyClosedIn B C) (c : C) (hc : IsIntegral A c) :
    ∃ b : B, IsIntegral A b ∧ algebraMap B C b = c := by
  obtain ⟨hinj, hh⟩ := isIntegrallyClosedIn_iff.mp h
  obtain ⟨b, hb⟩ := hh (hc.tower_top (A := B))
  refine ⟨b, ?_, hb⟩
  apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A B C) hinj).mp
  simpa only [IsScalarTower.coe_toAlgHom', hb] using hc

private theorem toNormalization_preimage_le {X Y : Scheme.{0}}
    (q : X ⟶ Y) [QuasiCompact q] [QuasiSeparated q] (U : Y.Opens) :
    q ⁻¹ᵁ U ≤ q.toNormalization ⁻¹ᵁ (q.fromNormalization ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, q.toNormalization_fromNormalization]

section

variable {X T Y : Scheme.{0}} (a : X ⟶ T) (f : T ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact (a ≫ f)] [QuasiSeparated (a ≫ f)]

/-- The comparison from normalizing in a map which factors through the original source. -/
def normalizationViaSource : (a ≫ f).normalization ⟶ f.normalization :=
  (a ≫ f).normalizationDesc (a ≫ f.toNormalization) f.fromNormalization
    (by rw [Category.assoc, f.toNormalization_fromNormalization])

theorem normalizationViaSource_comp :
    normalizationViaSource a f ≫ f.fromNormalization = (a ≫ f).fromNormalization :=
  (a ≫ f).normalizationDesc_comp _ _ _

theorem toNormalization_normalizationViaSource :
    (a ≫ f).toNormalization ≫ normalizationViaSource a f = a ≫ f.toNormalization :=
  (a ≫ f).toNormalization_normalizationDesc _ _ _

instance normalizationViaSource_integral : IsIntegralHom (normalizationViaSource a f) := by
  unfold normalizationViaSource
  infer_instance

private theorem normalizationViaSource_appLE_comp (U : Y.Opens) :
    let q := a ≫ f
    let V := f.fromNormalization ⁻¹ᵁ U
    let W := q.fromNormalization ⁻¹ᵁ U
    let e : W ≤ normalizationViaSource a f ⁻¹ᵁ V := by
      rw [← Scheme.Hom.comp_preimage, normalizationViaSource_comp]
    (normalizationViaSource a f).appLE V W e ≫
        q.toNormalization.appLE W (q ⁻¹ᵁ U) (toNormalization_preimage_le q U) =
      f.toNormalization.appLE V (f ⁻¹ᵁ U) (toNormalization_preimage_le f U) ≫
        a.app (f ⁻¹ᵁ U) := by
  dsimp only
  rw [Scheme.Hom.app_eq_appLE (f := a), Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  exact appLE_eq_of_hom_eq (toNormalization_normalizationViaSource a f) _ _ _ _

/-- If the original sections are integrally closed in the new source sections,
the relative-normalization comparison is an isomorphism on an affine chart. -/
theorem normalizationViaSource_appLE_isIso {U : Y.Opens} (hU : IsAffineOpen U)
    (hc : letI : Algebra Γ(T, f ⁻¹ᵁ U) Γ(X, (a ≫ f) ⁻¹ᵁ U) :=
        (a.app (f ⁻¹ᵁ U)).hom.toAlgebra
      IsIntegrallyClosedIn Γ(T, f ⁻¹ᵁ U) Γ(X, (a ≫ f) ⁻¹ᵁ U)) :
    let V := f.fromNormalization ⁻¹ᵁ U
    let W := (a ≫ f).fromNormalization ⁻¹ᵁ U
    IsIso ((normalizationViaSource a f).appLE V W
      (by rw [← Scheme.Hom.comp_preimage, normalizationViaSource_comp])) := by
  let q := a ≫ f
  let V := f.fromNormalization ⁻¹ᵁ U
  let W := q.fromNormalization ⁻¹ᵁ U
  let e : W ≤ normalizationViaSource a f ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, normalizationViaSource_comp]
  let A := Γ(Y, U)
  let B := Γ(T, f ⁻¹ᵁ U)
  let C := Γ(X, q ⁻¹ᵁ U)
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra B C := (a.app (f ⁻¹ᵁ U)).hom.toAlgebra
  letI : Algebra A C := (q.app U).hom.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  let el : Γ(f.normalization, V) ≅ CommRingCat.of (integralClosure A B) :=
    f.normalizationObjIso hU
  let er : Γ(q.normalization, W) ≅ CommRingCat.of (integralClosure A C) :=
    q.normalizationObjIso hU
  let l : Γ(f.normalization, V) ⟶ B :=
    el.hom ≫ CommRingCat.ofHom (Subalgebra.val _).toRingHom
  let r : Γ(q.normalization, W) ⟶ C :=
    er.hom ≫ CommRingCat.ofHom (Subalgebra.val _).toRingHom
  let v := (normalizationViaSource a f).appLE V W e
  have h : v ≫ r = l ≫ a.app (f ⁻¹ᵁ U) := calc
    _ = v ≫ q.toNormalization.appLE W (q ⁻¹ᵁ U) (toNormalization_preimage_le q U) :=
      congrArg (fun g => v ≫ g) (q.normalizationObjIso_hom_val hU)
    _ = _ := (normalizationViaSource_appLE_comp a f U).trans
      (congrArg (fun g => g ≫ a.app (f ⁻¹ᵁ U)) (f.normalizationObjIso_hom_val hU)).symm
  have hi : Function.Injective (a.app (f ⁻¹ᵁ U)) := (isIntegrallyClosedIn_iff.mp hc).1
  have hl : Function.Injective l := Subtype.val_injective.comp el.commRingCatIsoToRingEquiv.injective
  have hr : Function.Injective r := Subtype.val_injective.comp er.commRingCatIsoToRingEquiv.injective
  apply (ConcreteCategory.isIso_iff_bijective v).mpr
  constructor
  · intro x y hxy
    apply hl
    apply hi
    exact (ConcreteCategory.congr_hom h x).symm.trans
      ((congrArg r hxy).trans (ConcreteCategory.congr_hom h y))
  · intro y
    have hy : IsIntegral A (r y) := (er.hom y).property
    obtain ⟨b, hb, hby⟩ := integralClosureTower_exists (A := A) hc (r y) hy
    refine ⟨el.inv ⟨b, hb⟩, hr ?_⟩
    have hs : l (el.inv ⟨b, hb⟩) = b := by
      change (el.hom (el.inv ⟨b, hb⟩)).val = b
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
      rfl
    exact (ConcreteCategory.congr_hom h _).trans
      ((congrArg (a.app (f ⁻¹ᵁ U)) hs).trans hby)

end

#print axioms normalizationViaSource_appLE_isIso

end

end MumfordUpstream.FiniteCoverCompactification
