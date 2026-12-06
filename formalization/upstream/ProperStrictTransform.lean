import MumfordUpstream.SchemeImageOpenBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The strict transform of a closed subscheme on a proper modification is proper. -/

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {X Y M S : Scheme.{0}} (p : M ⟶ X) (i : Y ⟶ X) (U : X.Opens)

private abbrev preimage := pullback.fst p i

def strictTransformOffOpen : (pullback p i).Opens := (preimage p i ≫ p) ⁻¹ᵁ U

def strictTransformParameter : (strictTransformOffOpen p i U).toScheme ⟶ M :=
  (strictTransformOffOpen p i U).ι ≫ preimage p i

/-- The strict transform is the scheme-theoretic image of the inverse
divisor on the open where the modification is an isomorphism. -/
abbrev strictTransformScheme := (strictTransformParameter p i U).image

def strictTransformInclusion : strictTransformScheme p i U ⟶ M := (strictTransformParameter p i U).imageι

instance strictTransformInclusion_closed : IsClosedImmersion (strictTransformInclusion p i U) :=
  inferInstanceAs (IsClosedImmersion (strictTransformParameter p i U).imageι)

theorem strictTransform_proper (q : X ⟶ S) [IsProper p] [IsProper q] :
    IsProper (strictTransformInclusion p i U ≫ p ≫ q) := inferInstance

#print axioms strictTransform_proper

end
end AlgebraicGeometry
