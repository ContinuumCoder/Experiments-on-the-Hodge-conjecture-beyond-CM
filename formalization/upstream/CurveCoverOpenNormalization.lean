import MumfordUpstream.CurveCoverCompactImage
import MumfordUpstream.RationalOpenGlobalRectangle

/-! # The compact-cover comparison over the open finite cover -/

namespace MumfordUpstream.CurveCoverOpenNormalization

open CategoryTheory Limits TopologicalSpace Set
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward
open Mumford.CurveConstantExtension Mumford.FiniteDirectImage
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.RationalOpenGlobalRectangle

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev Q := ModuleCat.{0} ℚ
private abbrev Γ := rationalGlobalSections
private abbrev P := @rationalSheafPushforward
private abbrev R := @derivedRationalPushforward
private abbrev H (X : TopCat.{0}) := rationalHypercohomology X 1

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Q).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive where map_add := rfl
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).PreservesInjectiveObjects :=
  rationalPushforward_preservesInjectives f

variable {U X S B : TopCat.{0}} [T2Space U] [T2Space X]
  (i : U ⟶ X) (j : S ⟶ B) (f : U ⟶ S) (g : X ⟶ B) (h : i ≫ g = f ≫ j)
  (hf : IsClosedMap f) (hfin : ∀ s : S, (f ⁻¹' ({s} : Set S)).Finite)
  (hg : IsClosedMap g) (hgin : ∀ b : B, (g ⁻¹' ({b} : Set B)).Finite)

private abbrev M := (P f).obj (constantRationalSheaf U)
private abbrev A := constantRationalComplex U
private abbrev L := (DerivedCategory.Plus.singleFunctor (RationalSheaves S) 0).obj (M f)

include hf hfin in
/-- The entire derived pushforward of the constant sheaf along the open
finite cover identifies with its degree-zero direct image. -/
def finiteCoverSingleIso : (R f).obj (A (U := U)) ≅ L f := by
  let : PreservesFiniteColimits (P f) := finitePushforward_preservesFiniteColimits f hf hfin
  exact rightDerivedSingleTransport (P f) (Iso.refl _) 0

/-- Passing through the compactification rectangle gives exactly the
ordinary finite-pushforward comparison on the open covering curve. -/
theorem coverOpenCohomologyIso_normalized :
    (coverOpenCohomologyIso i j f g h hf hfin hg hgin).hom =
      (H S).map (finiteCoverSingleIso f hf hfin).inv ≫
        (hypercohomology_pushforwardIso f 1 (A (U := U))).hom := by
  let K := A (U := U)
  let F := (R f).obj K
  let G := (R i).obj K
  let α := finiteCoverSingleIso f hf hfin
  let β := (derivedDirectImageRectangleIso i j f g h).app K
  let D := directImageCoverSquareIso i j f g h hf hfin hg hgin
  let j₀ := hypercohomology_pushforwardIso j 1 (L f)
  let j₁ := hypercohomology_pushforwardIso j 1 F
  let f₀ := hypercohomology_pushforwardIso f 1 K
  let g₀ := hypercohomology_pushforwardIso g 1 G
  let i₀ := hypercohomology_pushforwardIso i 1 K
  have hD : D.hom = β.hom ≫ (R j).map α.hom := rfl
  have hβ₀ := derivedSections_pushforwardIso_rectangle i j f g h K
  have hβ := congrArg (DerivedCategory.Plus.homologyFunctor Q 1).map hβ₀
  change (DerivedCategory.Plus.homologyFunctor Q 1).map
      ((derivedSections_pushforwardIso g).hom.app G ≫ (derivedSections_pushforwardIso i).hom.app K) = _ at hβ
  simp only [Functor.map_comp] at hβ
  have h₁ : g₀.hom ≫ i₀.hom = (H B).map β.hom ≫ j₁.hom ≫ f₀.hom := hβ
  have h₂ : (H B).map ((R j).map α.hom) ≫ j₀.hom = j₁.hom ≫ (H S).map α.hom := by
    have hn := congrArg (DerivedCategory.Plus.homologyFunctor Q 1).map
      ((derivedSections_pushforwardIso j).hom.naturality α.hom)
    simp only [Functor.map_comp] at hn
    exact hn
  let DH := (H B).mapIso D
  let AH := (H S).mapIso α
  change j₀.inv ≫ DH.inv ≫ g₀.hom ≫ i₀.hom = AH.inv ≫ f₀.hom
  apply (cancel_epi (DH.hom ≫ j₀.hom)).mp
  simp only [Category.assoc, j₀.hom_inv_id_assoc, DH.hom_inv_id_assoc]
  rw [h₁]
  have hw : DH.hom = (H B).map β.hom ≫ (H B).map ((R j).map α.hom) := by
    change (H B).map D.hom = _
    rw [hD, Functor.map_comp]
  rw [hw]
  simp only [Category.assoc, reassoc_of% h₂]
  change (H B).map β.hom ≫ j₁.hom ≫ f₀.hom =
      (H B).map β.hom ≫ j₁.hom ≫ AH.hom ≫ AH.inv ≫ f₀.hom
  rw [AH.hom_inv_id_assoc]

#print axioms coverOpenCohomologyIso_normalized

end

end MumfordUpstream.CurveCoverOpenNormalization
