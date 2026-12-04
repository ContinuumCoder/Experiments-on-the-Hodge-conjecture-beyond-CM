import MumfordUpstream.SupportedPushforward

/-! The bottom weight of homology of a projective closed set is the
image of a smooth proper cover, by proper cohomological descent.
This is the degree-five Gysin formulation for a projective fivefold. -/

namespace Mumford.Coniveau

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

/-- Deligne's bottom-weight localization in degree five. The closed
support is the union of the actual images of the proper maps. The
degree-three Gysin description is for smooth projective fourfold
sources and a smooth projective fivefold target. -/
def ProjectiveBoundaryLocalizationDegreeFive : Prop :=
  ∀ (X : Variety) (hX : 5 + 5 = 2 * X.complexDimension) (k : ℕ)
    (E : Fin k → Variety) (j : ∀ i, (E i).toOver ⟶ X.toOver)
    (_hProper : ∀ i, IsProper (j i).left) (hE : ∀ i, 3 + 5 = 2 * (E i).complexDimension),
    supportedCohomology X (⋃ i, range (pointsMap (j i))) 5 ≤
      ⨆ i, (pushforward (j i) 3 5 5 (hE i) hX).range

theorem supportedCohomology_le_divisorGysin_of_cover
    (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (X : Variety) (hX : 5 + 5 = 2 * X.complexDimension) (k : ℕ)
    (E : Fin k → Variety) (j : ∀ i, (E i).toOver ⟶ X.toOver)
    (hProper : ∀ i, IsProper (j i).left) (hE : ∀ i, 3 + 5 = 2 * (E i).complexDimension)
    (Z : Set X.analyticSpace) (hCover : Z ⊆ ⋃ i, range (pointsMap (j i))) :
    supportedCohomology X Z 5 ≤ ⨆ i, (pushforward (j i) 3 5 5 (hE i) hX).range :=
  (supportedCohomology_mono X hCover 5).trans (localization X hX k E j hProper hE)

#print axioms supportedCohomology_le_divisorGysin_of_cover

end
end Mumford.Coniveau
