import MumfordUpstream.SingularSheafPullback
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSupportedNaturality

/-! # The relative-to-supported singular cochain comparison commutes with pullbacks -/

namespace MumfordUpstream.SupportedSingularSectionsPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open MumfordUpstream.SingularSheafPullback MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {R : Type} [Ring R] (M : ModuleCat.{0} R) {X Y : TopCat.{0}} (f : X ⟶ Y)
  (O W : Opens Y)

private abbrev Xopen (P : Opens Y) := (Opens.map f).obj P
private abbrev Sᵧ := supportedSingularSheafSections M Y O W
private abbrev Sₓ := supportedSingularSheafSections M X (Xopen f O) (Xopen f W)
private abbrev rᵧ := OpenSheafComparison.singularSheafSectionsRestriction M Y
  (homOfLE (inf_le_left : W ⊓ O ≤ W))
private abbrev rₓ := OpenSheafComparison.singularSheafSectionsRestriction M X
  (homOfLE (inf_le_left : Xopen f W ⊓ Xopen f O ≤ Xopen f W))
private abbrev kᵧ := supportedSingularSheafSectionsIsoKernel M Y O W
private abbrev kₓ := supportedSingularSheafSectionsIsoKernel M X (Xopen f O) (Xopen f W)
private abbrev hᵧ := supportedSingularSheafSectionsInclusion M Y O W
private abbrev hₓ := supportedSingularSheafSectionsInclusion M X (Xopen f O) (Xopen f W)
private abbrev g := singularSheafSectionsPullback M f W

private theorem restriction_square : rᵧ M O W ≫ singularSheafSectionsPullback M f (W ⊓ O) =
    g M f W ≫ rₓ M f O W :=
  singularSheafSectionsPullback_naturality M f (homOfLE (inf_le_left : W ⊓ O ≤ W))

/-- Pullback on the actual supported singular-sheaf section complexes. -/
def supportedSectionsPullback : Sᵧ M O W ⟶ Sₓ M f O W :=
  (kᵧ M O W).hom ≫ kernel.map (rᵧ M O W) (rₓ M f O W) (g M f W)
    (singularSheafSectionsPullback M f (W ⊓ O)) (restriction_square M f O W) ≫ (kₓ M f O W).inv

/-- Forgetting support commutes with the supported section pullback. -/
theorem supportedSectionsPullback_inclusion :
    supportedSectionsPullback M f O W ≫ hₓ M f O W = hᵧ M O W ≫ g M f W := by
  let j := kernel.map (rᵧ M O W) (rₓ M f O W) (g M f W)
    (singularSheafSectionsPullback M f (W ⊓ O)) (restriction_square M f O W)
  have hx : (kₓ M f O W).hom ≫ kernel.ι (rₓ M f O W) = hₓ M f O W :=
    supportedSingularSheafSectionsIsoKernel_inclusion M X (Xopen f O) (Xopen f W)
  have hy : (kᵧ M O W).hom ≫ kernel.ι (rᵧ M O W) = hᵧ M O W :=
    supportedSingularSheafSectionsIsoKernel_inclusion M Y O W
  have hh : j ≫ kernel.ι (rₓ M f O W) = kernel.ι (rᵧ M O W) ≫ g M f W := kernel.lift_ι _ _ _
  change ((kᵧ M O W).hom ≫ j ≫ (kₓ M f O W).inv) ≫ hₓ M f O W = _
  rw [← hx, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact (congrArg ((kᵧ M O W).hom ≫ ·) hh).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g M f W) hy))

private abbrev mapOfPairs := inverseImageOpenMap f W
private abbrev relY := relativeOpenSubspace (O : Set Y) W
private abbrev relX := relativeOpenSubspace (Xopen f O : Set X) (Xopen f W)
private abbrev relMapsTo : MapsTo (mapOfPairs f W) (relX f O W) (relY O W) := fun _ hx => hx

/-- The canonical comparison between actual relative singular cochains and
supported singular-sheaf sections is natural for arbitrary maps of pairs. -/
theorem relativeToSupported_pullback_square :
    SupportedRelativeMap.relativeToSupportedSheafSections M Y O W ≫ supportedSectionsPullback M f O W =
      relativeSingularCochainsMap M (mapOfPairs f W) (relMapsTo f O W) ≫
        SupportedRelativeMap.relativeToSupportedSheafSections M X (Xopen f O) (Xopen f W) := by
  let i := hₓ M f O W
  let j := hᵧ M O W
  have : Mono i := RelativeSupportedNaturality.supportedSingularSheafSectionsInclusion_mono M X (Xopen f O) (Xopen f W)
  apply (cancel_mono i).1
  let d := relativeSingularCochainsMap M (mapOfPairs f W) (relMapsTo f O W)
  let cᵧ := relativeCochainInclusion M (TopCat.of W) (relY O W)
  let cₓ := relativeCochainInclusion M (TopCat.of (Xopen f W)) (relX f O W)
  let p := Functor.singularPullback M (mapOfPairs f W)
  let a := OpenSheafComparison.singularCochainsToOpenSheafSections M Y W
  let b := OpenSheafComparison.singularCochainsToOpenSheafSections M X (Xopen f W)
  let u := SupportedRelativeMap.relativeToSupportedSheafSections M Y O W
  let v := SupportedRelativeMap.relativeToSupportedSheafSections M X (Xopen f O) (Xopen f W)
  let q := supportedSectionsPullback M f O W
  have h₁ : q ≫ i = j ≫ g M f W := supportedSectionsPullback_inclusion M f O W
  have h₂ : u ≫ j = cᵧ ≫ a := SupportedRelativeMap.relativeToSupportedSheafSections_inclusion M Y O W
  have h₃ : v ≫ i = cₓ ≫ b := SupportedRelativeMap.relativeToSupportedSheafSections_inclusion M X (Xopen f O) (Xopen f W)
  have h₄ : a ≫ g M f W = p ≫ b := singularSheafSectionsPullback_unit M f W
  have h₅ : d ≫ cₓ = cᵧ ≫ p := relativeCochainInclusion_naturality M (mapOfPairs f W) (relMapsTo f O W)
  change (u ≫ q) ≫ i = (d ≫ v) ≫ i
  calc
    _ = u ≫ (q ≫ i) := Category.assoc _ _ _
    _ = u ≫ (j ≫ g M f W) := congrArg (u ≫ ·) h₁
    _ = (u ≫ j) ≫ g M f W := (Category.assoc _ _ _).symm
    _ = (cᵧ ≫ a) ≫ g M f W := congrArg (· ≫ g M f W) h₂
    _ = cᵧ ≫ (a ≫ g M f W) := Category.assoc _ _ _
    _ = cᵧ ≫ (p ≫ b) := congrArg (cᵧ ≫ ·) h₄
    _ = (cᵧ ≫ p) ≫ b := (Category.assoc _ _ _).symm
    _ = (d ≫ cₓ) ≫ b := congrArg (· ≫ b) h₅.symm
    _ = d ≫ (cₓ ≫ b) := Category.assoc _ _ _
    _ = d ≫ (v ≫ i) := congrArg (d ≫ ·) h₃.symm
    _ = _ := (Category.assoc _ _ _).symm

#print axioms relativeToSupported_pullback_square

end

end MumfordUpstream.SupportedSingularSectionsPullback
