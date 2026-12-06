import MumfordUpstream.CartierLogOpenAffineSections
import MumfordUpstream.AffineResidueClosedSection
import MumfordUpstream.AlgebraicExteriorToPushforward
import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.PullbackComposition

/-! The rings of the two actual closed affine opens fit in a
commutative square with the rings of their ambient affine opens. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

attribute [local instance] sectionAlgebra

variable {X Y : Over complexBase} {C D : Scheme.{0}}
  (f : X ⟶ Y) [IsOpenImmersion f.left] (i : C ⟶ Y.left) (j : D ⟶ X.left)
  (u : D ⟶ C) (h : j ≫ f.left = u ≫ i) (U : X.left.Opens)

private abbrev R := f.left ''ᵁ U
private abbrev V := i ⁻¹ᵁ (R f U)
private abbrev W := j ⁻¹ᵁ U
private abbrev C₀ : Over complexBase := Over.mk (i ≫ Y.hom)
private abbrev D₀ : Over complexBase := Over.mk (j ≫ X.hom)

local instance closedAmbientSectionAlgebra : Algebra ℂ Γ(C,V f i U) :=
  specSectionScalarAlgebra (i ≫ Y.hom) (V f i U)

local instance closedRegularSectionAlgebra : Algebra ℂ Γ(D,W j U) :=
  specSectionScalarAlgebra (j ≫ X.hom) (W j U)

def closedAffineOpenMap : D₀ j ⟶ C₀ i :=
  Over.homMk u (by
    change u ≫ i ≫ Y.hom = j ≫ X.hom
    rw [← Category.assoc,← h,Category.assoc,Over.w f])

include h in
theorem closedOpenPreimage_le : W j U ≤ u ⁻¹ᵁ V f i U := by
  intro x hx
  have h' : i (u x) = f.left (j x) := (congrArg (fun a : D ⟶ Y.left => a x) h).symm
  exact ⟨j x,hx,h'.symm⟩

include h in
theorem closedOpenPreimage_eq : W j U = u ⁻¹ᵁ V f i U := by
  apply le_antisymm (closedOpenPreimage_le f i j u h U)
  intro x hx
  have h' : i (u x) = f.left (j x) :=
    (congrArg (fun a : D ⟶ Y.left => a x) h).symm
  change i (u x) ∈ f.left ''ᵁ U at hx
  obtain ⟨y,hy,hy'⟩ := hx
  have he : y = j x := f.left.isOpenEmbedding.injective (hy'.trans h')
  change j x ∈ U
  exact he ▸ hy

private theorem appLE_of_hom_eq {A B : Scheme.{0}} {a b : A ⟶ B} (hab : a = b)
    (P : B.Opens) (Q : A.Opens) (ha : Q ≤ a ⁻¹ᵁ P) (hb : Q ≤ b ⁻¹ᵁ P) :
    a.appLE P Q ha = b.appLE P Q hb := by
  subst b
  rfl

/-- The actual pullback of functions, followed by restriction to the
closed affine part of the source open. -/
def closedOpenSectionsMap : Γ(C,V f i U) →ₐ[ℂ] Γ(D,W j U) :=
  (sectionRestriction (D₀ j) (homOfLE (closedOpenPreimage_le f i j u h U)).op).comp
    (sectionPullback (closedAffineOpenMap f i j u h) (V f i U))

theorem closedOpenSectionsMap_square :
    (closedSectionAlgebraMap X j U).comp (logOpenImageAlgEquiv f U).toAlgHom =
      (closedOpenSectionsMap f i j u h U).comp (closedSectionAlgebraMap Y i (R f U)) := by
  apply AlgHom.ext
  intro x
  have he₀ : (f.left.appIso U).hom ≫ j.app U = i.app (R f U) ≫
      u.appLE (V f i U) (W j U) (closedOpenPreimage_le f i j u h U) := by
    rw [f.left.appIso_hom', Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_of_hom_eq h _ _ _ _
  have he := ConcreteCategory.congr_hom he₀ x
  change j.app U ((f.left.appIso U).hom x) =
    u.appLE (V f i U) (W j U) (closedOpenPreimage_le f i j u h U) (i.app (R f U) x) at he
  exact he

attribute [-instance] closedRegularSectionAlgebra in
theorem closedOpenExteriorPullback_section (q : ℕ) (w : exteriorForms (C₀ i) q (op (V f i U))) :
    letI : Algebra ℂ Γ(D,W j U) := Algebraic.Sheaves.sectionAlgebra (D₀ j) (W j U)
    (exteriorModuleSheaf (D₀ j) q).val.map (homOfLE (closedOpenPreimage_le f i j u h U)).op
        ((exteriorModuleSheafToPushforward (closedAffineOpenMap f i j u h) q).val.app
          (op (V f i U)) (nativeExteriorSection (C₀ i) q (V f i U) w)) =
      nativeExteriorSection (D₀ j) q (W j U)
        (formsMap (CommAlgCat.ofHom (closedOpenSectionsMap f i j u h U)) q w) := by
  let k := closedAffineOpenMap f i j u h
  let v := closedOpenPreimage_le f i j u h U
  let r := (homOfLE v).op
  let V₀ := k.left ⁻¹ᵁ V f i U
  let : Algebra ℂ Γ(D,V₀) := Algebraic.Sheaves.sectionAlgebra (D₀ j) V₀
  let : Algebra ℂ Γ(D,W j U) := Algebraic.Sheaves.sectionAlgebra (D₀ j) (W j U)
  let s := CommAlgCat.ofHom (sectionPullback k (V f i U))
  let t := CommAlgCat.ofHom (sectionRestriction (D₀ j) r)
  have h₁ := exteriorModuleSheafToPushforward_native k q (V f i U) w
  change (exteriorModuleSheafToPushforward k q).val.app (op (V f i U))
      (nativeExteriorSection (C₀ i) q (V f i U) w) =
    nativeExteriorSection (D₀ j) q V₀ (formsMap s q w) at h₁
  have h₂ := nativeExteriorSection_restrict (D₀ j) q v (formsMap s q w)
  change (exteriorModuleSheaf (D₀ j) q).val.map r
      (nativeExteriorSection (D₀ j) q V₀ (formsMap s q w)) =
    nativeExteriorSection (D₀ j) q (W j U) (formsMap t q (formsMap s q w)) at h₂
  refine (congrArg ((exteriorModuleSheaf (D₀ j) q).val.map r) h₁).trans (h₂.trans ?_)
  apply congrArg (nativeExteriorSection (D₀ j) q (W j U))
  exact (formsMap_comp s t q w).symm

#print axioms closedOpenSectionsMap_square
#print axioms closedOpenExteriorPullback_section

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
