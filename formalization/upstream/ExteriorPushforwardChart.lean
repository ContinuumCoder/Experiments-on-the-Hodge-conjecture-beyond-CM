import MumfordUpstream.AlgebraicExteriorToPushforward
import MumfordUpstream.CubicProjectiveExteriorSectionsIso
import MumfordUpstream.AlgebraicExteriorOpenRestriction

/-! On a chart where the geometric map is an isomorphism, pullback of
native exterior sections is an isomorphism. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Module
open CubicProjectiveExteriorSections CubicProjectiveFreeSections CubicProjectiveExteriorSectionsIso
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {X Y : Over complexBase} (q : ℕ)

/-- Exterior coefficients on a framed affine open are the sections
of the actual exterior module sheaf on that open. -/
theorem nativeExteriorSection_of_affineOpen_basis_bijective (U : Y.left.Opens)
    [IsAffine (Open.AffineIsoEvaluation.openOver Y U).left] {ι : Type} [Fintype ι] [LinearOrder ι]
    (b : Basis ι (Affine.ExteriorRestrictions.globalCoordinateAlgebra (Open.AffineIsoEvaluation.openOver Y U))
      Ω[(Affine.ExteriorRestrictions.globalCoordinateAlgebra (Open.AffineIsoEvaluation.openOver Y U))⁄ℂ]) :
    Function.Bijective (nativeExteriorSection Y q U) := by
  let Z := Open.AffineIsoEvaluation.openOver Y U
  let f := Open.AffineIsoEvaluation.openInclusion Y U
  let T : Z.left.Opens := ⊤
  let ev := sectionEvaluation Z.left T
  let e := ev.mapIso (Exterior.OpenSheaf.exteriorOpenSheafIso f q)
  let g := Open.ExteriorPresheaf.exteriorOpenModuleMap f q (op T)
  let : IsIso g := Open.ExteriorPresheaf.exteriorOpenModuleMap_isIso f q (op T)
  have hZ := affineNativeExteriorSection_bijective Z b q
  have hImage : f.left ''ᵁ T = U := U.ι_image_top
  suffices hs : Function.Bijective (nativeExteriorSection Y q (f.left ''ᵁ T)) by
    exact (congrArg (fun W => Function.Bijective (nativeExteriorSection Y q W)) hImage).mp hs
  let t := nativeExteriorSection Y q (f.left ''ᵁ T)
  have hh : (fun x => e.hom (t x)) = fun x => nativeExteriorSection Z q T (g x) :=
    funext (nativeExteriorSection_openImmersion f q T)
  have hc : Function.Bijective (fun x => e.hom (t x)) :=
    hh.symm ▸ hZ.comp (ConcreteCategory.bijective_of_isIso g)
  refine ⟨fun a b hab => hc.injective (congrArg e.hom hab), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hc.surjective (e.hom y)
  exact ⟨x, (ConcreteCategory.bijective_of_isIso e.hom).injective hx⟩

/-- Pullback of regular functions on an open is invertible if the
restriction of the scheme map over that open is an isomorphism. -/
theorem app_isIso_of_morphismRestrict_isIso {A B : Scheme.{0}} (f : A ⟶ B)
    (U : B.Opens) [IsIso (f ∣_ U)] : IsIso (f.app U) := by
  let s := A.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op
  let : IsIso s := inferInstanceAs
    (IsIso (A.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op))
  have h' : IsIso (f.app (U.ι ''ᵁ ⊤) ≫ s) := by
    rw [← morphismRestrict_appTop f U]
    infer_instance
  have h := IsIso.of_isIso_comp_right (f.app (U.ι ''ᵁ ⊤)) s
  exact (congrArg (fun W => IsIso (f.app W)) U.ι_image_top).mp h

/-- On an open where the scheme map is an isomorphism, the canonical
exterior morphism is bijective on sections whenever the two native
exterior coefficient modules compute sections there. -/
theorem exteriorModuleSheafToPushforward_app_bijective_of_chart (f : X ⟶ Y)
    (U : Y.left.Opens) [IsIso (f.left ∣_ U)]
    (hY : Function.Bijective (nativeExteriorSection Y q U))
    (hX : Function.Bijective (nativeExteriorSection X q (f.left ⁻¹ᵁ U))) :
    Function.Bijective ((exteriorModuleSheafToPushforward f q).val.app (op U)) := by
  let : IsIso (f.left.app U) := app_isIso_of_morphismRestrict_isIso f.left U
  let p := sectionPullback f U
  let e := AlgEquiv.ofBijective p (ConcreteCategory.bijective_of_isIso (f.left.app U))
  let v := exteriorFormsEquivOfAlgEquiv e q
  let a := nativeExteriorSection Y q U
  let b := nativeExteriorSection X q (f.left ⁻¹ᵁ U)
  let g := (exteriorModuleSheafToPushforward f q).val.app (op U)
  have h (x : (exteriorModulePresheaf Y q).obj (op U)) : g (a x) = b (v x) :=
    exteriorModuleSheafToPushforward_native f q U x
  have h' : Function.Bijective (fun x : (exteriorModulePresheaf Y q).obj (op U) => g (a x)) := by
    rw [funext h]
    exact hX.comp v.bijective
  constructor
  · intro y z he
    obtain ⟨x, rfl⟩ := hY.surjective y
    obtain ⟨w, rfl⟩ := hY.surjective z
    exact congrArg a (h'.injective he)
  · intro y
    obtain ⟨x, hx⟩ := h'.surjective y
    exact ⟨a x, hx⟩

#print axioms nativeExteriorSection_of_affineOpen_basis_bijective
#print axioms exteriorModuleSheafToPushforward_app_bijective_of_chart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
