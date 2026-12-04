import Mumford.RationalCoefficientSheaves
import OAI.AlgebraicTopology.Support.SheafCohomology

/-! # Constant-sheaf restriction and forgetting rational scalars -/

namespace MumfordUpstream.SupportCoefficientNormalization

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.RationalCoefficientSheaves
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev qPre (X : TopCat.{0}) := (Functor.const (Opens X)ᵒᵖ).obj Q

local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev qUnit (X : TopCat.{0}) := toSheafify (J X) (qPre X)

private abbrev topAdj (X : TopCat.{0}) :=
  constantSheafAdj (J X) C (isTerminalTop : IsTerminal (⊤ : Opens X))

private abbrev gammaAdj (X : TopCat.{0}) := constantSheafΓAdj (J X) C

private theorem topAdjHomEquiv (X : TopCat.{0}) (B : RationalSheaves X)
    (f : constantRationalSheaf X ⟶ B) :
    (topAdj X).homEquiv Q B f = (qUnit X ≫ f.hom).app (op ⊤) := by
  rw [Adjunction.homEquiv_unit]
  rfl

private theorem topAdjUnit (X : TopCat.{0}) : (topAdj X).unit.app Q = (qUnit X).app (op ⊤) := by
  let A := constantRationalSheaf X
  let s := (sheafSections (J X) C).obj (op (⊤ : Opens X))
  have h := topAdjHomEquiv X (constantRationalSheaf X) (𝟙 _)
  have h₀ : (topAdj X).homEquiv Q A (𝟙 A) = (topAdj X).unit.app Q :=
    (Adjunction.homEquiv_unit (topAdj X) Q A (𝟙 A)).trans
      ((congrArg ((topAdj X).unit.app Q ≫ ·) (s.map_id A)).trans (Category.comp_id _))
  have h₁ : (qUnit X ≫ 𝟙 (constantRationalSheaf X).obj).app (op ⊤) = (qUnit X).app (op ⊤) :=
    congrArg (fun f : qPre X ⟶ (constantRationalSheaf X).obj => f.app (op ⊤)) (Category.comp_id (qUnit X))
  exact h₀.symm.trans (h.trans h₁)

/-- The constant restriction takes augmented constant sections to augmented constant sections. -/
theorem rationalConstantRestriction_unit {U X : TopCat.{0}} (j : U ⟶ X) :
    qUnit X ≫ (constantSheafRestriction j).hom =
      Functor.whiskerLeft (Opens.map j).op (qUnit U) := by
  let A := constantRationalSheaf U
  let B := (rationalSheafPushforward j).obj A
  let eX := rationalGlobalSections_topIso X
  let eU := rationalGlobalSections_topIso U
  let d := rationalGlobalSections_pushforwardIso j
  let f := constantSheafRestriction j
  have hΓ : (gammaAdj X).unit.app Q ≫ (rationalGlobalSections X).map f =
      (gammaAdj U).unit.app Q ≫ d.inv.app A := by
    exact (Adjunction.homEquiv_unit (gammaAdj X) _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hX : (gammaAdj X).unit.app Q ≫ eX.hom.app (constantRationalSheaf X) =
      (topAdj X).unit.app Q :=
    Adjunction.unit_rightAdjointUniq_hom_app (gammaAdj X) (topAdj X) Q
  have hU : (gammaAdj U).unit.app Q ≫ eU.hom.app A = (topAdj U).unit.app Q :=
    Adjunction.unit_rightAdjointUniq_hom_app (gammaAdj U) (topAdj U) Q
  have hd : d.inv.app A ≫ eX.hom.app B = eU.hom.app A := by
    change (eU.hom.app A ≫ 𝟙 _ ≫ eX.inv.app B) ≫ eX.hom.app B = _
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    exact Category.comp_id (eU.hom.app A)
  have hnat := eX.hom.naturality f
  have hh : (topAdj X).homEquiv Q B f = (topAdj U).unit.app Q := by
    rw [Adjunction.homEquiv_unit, ← hX, Category.assoc, ← hnat, ← Category.assoc, hΓ,
      Category.assoc, hd, hU]
  have htop : (qUnit X ≫ f.hom).app (op ⊤) =
      (Functor.whiskerLeft (Opens.map j).op (qUnit U)).app (op ⊤) := by
    rw [← topAdjHomEquiv X B f, hh, topAdjUnit]
    rfl
  apply ((constantPresheafAdj C (isTerminalTop : IsTerminal (⊤ : Opens X))).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact htop

private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev aUnit (X : TopCat.{0}) :=
  toSheafify (J X) ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of ℚ))

private abbrev uUnit (X : TopCat.{0}) := Functor.whiskerRight (qUnit X) UQ

/-- Forgetting rational scalars takes the canonical constant-sheaf restriction
to the pinned additive constant-sheaf restriction, with the specified constant isomorphisms. -/
theorem rationalConstantRestriction_forget {U X : TopCat.{0}} (j : U ⟶ X) :
    (rationalSheafForget X).map (constantSheafRestriction j) ≫
      (rationalSheafForgetPushforwardIso j).hom.app (constantRationalSheaf U) ≫
      (TopCat.Sheaf.pushforward Ab j).map (rationalSheafForgetConstantIso U).hom =
    (rationalSheafForgetConstantIso X).hom ≫ constantRestriction j (AddCommGrpCat.of ℚ) := by
  let a := ((rationalSheafForget X).map (constantSheafRestriction j)).hom
  let e := (rationalSheafForgetConstantIso X).hom.hom
  let q := (rationalSheafForgetConstantIso X).inv.hom
  let p := (rationalSheafForgetConstantIso U).hom.hom
  let W := (Functor.whiskeringLeft (Opens X)ᵒᵖ (Opens U)ᵒᵖ Ab).obj (Opens.map j).op
  let b := (constantRestriction j (AddCommGrpCat.of ℚ)).hom
  let u := uUnit X
  let v := uUnit U
  have hq : aUnit X ≫ q = u := by
    have h := rationalSheafForgetConstantIso_unit X
    exact (congrArg (· ≫ q) h).symm.trans (by
      change (u ≫ e) ≫ q = u
      rw [Category.assoc]
      change u ≫ (sheafToPresheaf (J X) Ab).map
        ((rationalSheafForgetConstantIso X).hom ≫ (rationalSheafForgetConstantIso X).inv) = u
      rw [Iso.hom_inv_id]
      exact Category.comp_id u)
  have hA : u ≫ a = W.map v := by
    apply NatTrans.ext
    funext V
    exact congrArg (fun f => UQ.map (f.app V)) (rationalConstantRestriction_unit j)
  have hB : aUnit X ≫ b = W.map (aUnit U) :=
    toSheafify_constantRestriction j (AddCommGrpCat.of ℚ)
  apply (cancel_epi (rationalSheafForgetConstantIso X).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext
  · exact ((TopCat.Sheaf.pushforward Ab j).obj
      ((constantSheaf (J U) Ab).obj (AddCommGrpCat.of ℚ))).property
  · change aUnit X ≫ (q ≫ a ≫ 𝟙 _ ≫ W.map p) = aUnit X ≫ b
    rw [Category.id_comp]
    calc
      _ = (aUnit X ≫ q) ≫ a ≫ W.map p := by simp only [Category.assoc]
      _ = (u ≫ a) ≫ W.map p := by rw [hq, Category.assoc]
      _ = W.map v ≫ W.map p := by rw [hA]
      _ = _ := by
        rw [← W.map_comp]
        rw [rationalSheafForgetConstantIso_unit U, hB]

end

end MumfordUpstream.SupportCoefficientNormalization
