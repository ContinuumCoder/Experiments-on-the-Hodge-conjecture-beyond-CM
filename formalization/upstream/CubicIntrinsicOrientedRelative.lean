import MumfordUpstream.CubicOrientedSourceShiftComparison
import MumfordUpstream.CubicOrientedSupportRegularBetti
import MumfordUpstream.CubicRegularOrientationScalarGlobal

/-! The positively normalized intrinsic relative comparison and the
regular Betti restriction of the fixed cubic carry the same class. -/

namespace MumfordUpstream.CubicOrientedDeligneComparison

open CategoryTheory TopologicalSpace
open CubicAmbientTopology CubicProjectiveTopology CubicIntrinsicIHRelativeDeck
open CubicSupportDeligneComparison CubicIntrinsicShiftedImageDeck CubicNormalizedIntrinsicDeck
open CubicGeometricSupportBetti CubicOrientedSourceShiftComparison
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private abbrev Ab := AddCommGrpCat.{0}
private abbrev X : TopCat.{0} := ambientTop
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance intrinsicOrientedSheafDerived : HasDerivedCategory (X.Sheaf Ab) := HasDerivedCategory.standard _
local instance intrinsicOrientedAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance intrinsicOrientedSectionsAdditive : Γ.Additive := ⟨by intros; rfl⟩

private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev G := Γ.rightDerivedFunctorPlus
private abbrev B := G ⋙ H
private abbrev j := ((DerivedCategory.Plus.TStructure.t (C := X.Sheaf Ab)).truncLEι 5).app compactCubicAdditiveSupportModel
private abbrev d := compactShiftedAdditiveImageH6Iso
private abbrev b := compactRelativeBettiToDerivedSupportIso 6

private abbrev orientedComparison := compactCubicOrientedAdditiveDeligneIso ≪≫ compactOrientedClosedShiftIso

private theorem orientedGlobalComparison_eq_shifted :
    B.mapIso orientedComparison ≪≫ d = compactOrientedSupportIH4Iso := by
  let u := compactCubicOrientedAdditiveDeligneIso
  let p := compactOrientedClosedShiftIso
  have h : B.mapIso p ≪≫ d = _ := compactOrientedClosedShiftIH4Iso
  calc
    _ = B.mapIso u ≪≫ (B.mapIso p ≪≫ d) := by
      apply Iso.ext
      change B.map (u.hom ≫ p.hom) ≫ d.hom = B.map u.hom ≫ B.map p.hom ≫ d.hom
      rw [B.map_comp,Category.assoc]
    _ = _ := congrArg (B.mapIso u ≪≫ ·) h

private theorem compactOrientedAmbientRelative_eq_shifted :
    compactOrientedAmbientRelative = compactComparedRelative orientedComparison := by
  apply LinearMap.ext
  intro x
  let s := orientedComparison
  let i := compactOrientedSupportIH4Iso
  have h : i.inv = d.inv ≫ B.map s.inv := congrArg Iso.inv orientedGlobalComparison_eq_shifted.symm
  change b.inv (B.map j (i.inv x)) = b.inv (B.map (s.inv ≫ j) (d.inv x))
  rw [h,B.map_comp]
  rfl

/-- The same nonzero scalar relates the two comparisons on every class. -/
theorem compactOrientedAmbientRelative_scalar :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ x : compactWitnessIH4,
      compactOrientedAmbientRelative x = q • (compactIntrinsicIH4RelativeGermKernelEquiv x).val := by
  rw [compactOrientedAmbientRelative_eq_shifted]
  exact compactComparedRelative_scalar orientedComparison

#print axioms compactOrientedAmbientRelative_scalar

end
end MumfordUpstream.CubicOrientedDeligneComparison
