import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.ModuleSheaf

/-! Kähler exterior forms as an actual module sheaf on the Zariski site.
The restriction maps retain the structure-ring action. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.LocalizationNaturality
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.ModuleSheaf
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable (Z : Over complexBase)

abbrev sectionRing (U : Z.left.Opensᵒᵖ) := Γ(Z.left, U.unop)

local notation "R" => sectionRing

local instance sectionAlgebra (U : Z.left.Opensᵒᵖ) : Algebra ℂ (R Z U) :=
  OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport.specSectionScalarAlgebra
    Z.hom U.unop

abbrev exteriorForms (q : ℕ) (U : Z.left.Opensᵒᵖ) :=
  ⋀[R Z U]^q Ω[R Z U⁄ℂ]

def sectionCoefficientExterior {U V : Z.left.Opensᵒᵖ}
    (f : U ⟶ V) (q : ℕ) : exteriorForms Z q U →+ exteriorForms Z q V :=
  (formsMap ((sectionAlgebraFunctor Z).map f) q).toAddMonoidHom

theorem sectionCoefficientExterior_smul {U V : Z.left.Opensᵒᵖ}
    (f : U ⟶ V) (q : ℕ) (r : R Z U) (w : exteriorForms Z q U) :
    sectionCoefficientExterior Z f q (r • w) =
      sectionRestriction Z f r • sectionCoefficientExterior Z f q w :=
  formsMap_smul ((sectionAlgebraFunctor Z).map f) q r w

theorem sectionCoefficientExterior_id (U : Z.left.Opensᵒᵖ) (q : ℕ)
    (w : exteriorForms Z q U) :
    sectionCoefficientExterior Z (𝟙 U) q w = w := by
  change formsMap ((sectionAlgebraFunctor Z).map (𝟙 U)) q w = w
  rw [(sectionAlgebraFunctor Z).map_id U, formsMap_id]

theorem sectionCoefficientExterior_comp {U V W : Z.left.Opensᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) (q : ℕ) (w : exteriorForms Z q U) :
    sectionCoefficientExterior Z (f ≫ g) q w =
      sectionCoefficientExterior Z g q (sectionCoefficientExterior Z f q w) := by
  change formsMap ((sectionAlgebraFunctor Z).map (f ≫ g)) q w = formsMap
    ((sectionAlgebraFunctor Z).map g) q (formsMap ((sectionAlgebraFunctor Z).map f) q w)
  rw [Functor.map_comp, formsMap_comp]

theorem sectionCoefficientExterior_eq {U V : Z.left.Opensᵒᵖ} (f : U ⟶ V) (q : ℕ)
    (w : exteriorForms Z q U) :
    letI : Algebra (R Z U) (R Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
    letI : IsScalarTower ℂ (R Z U) (R Z V) :=
      IsScalarTower.of_algebraMap_eq (fun c => ((sectionRestriction Z f).commutes c).symm)
    sectionCoefficientExterior Z f q w = coefficientExteriorMap ℂ (R Z U) (R Z V) q w := by
  let : Algebra (R Z U) (R Z V) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R Z U) (R Z V) :=
    IsScalarTower.of_algebraMap_eq (fun c => ((sectionRestriction Z f).commutes c).symm)
  exact (LinearMap.congr_fun (coefficientExteriorMap_restrict (R Z U) (R Z V) q) w).symm

abbrev exteriorModulePresheaf (q : ℕ) : Z.left.PresheafOfModules :=
  exteriorFormsModulePresheaf Z q

abbrev exteriorModuleSheaf (q : ℕ) : Z.left.Modules := exteriorFormsModuleSheaf Z q

/-- The restriction of OpenAI's structure-linear presheaf is the same pullback
used in the explicit pole and conormal comparisons. -/
theorem exteriorModulePresheaf_map {U V : Z.left.Opensᵒᵖ} (f : U ⟶ V) (q : ℕ)
    (w : exteriorForms Z q U) :
    (exteriorModulePresheaf Z q).map f w = sectionCoefficientExterior Z f q w := rfl

#print axioms exteriorModulePresheaf_map

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
