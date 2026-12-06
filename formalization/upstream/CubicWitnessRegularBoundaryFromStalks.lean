import MumfordUpstream.CubicWitnessRegularLocalizationOrientation
import MumfordUpstream.ResidueTriangleNormalization

/-! The normalized regular-pair comparison on degree-one sheaf cohomology
determines the actual boundary after applying derived global sections. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace Opposite
open Mumford.SingleDegreeNormalization MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexLocalizationPurity
open MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev X := schemeComplexPointsFunctor.obj Y
private abbrev Z := schemeComplexPointsFunctor.obj D
private abbrev f : Z ⟶ X := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev A := X.Sheaf AddCommGrpCat.{0}
private abbrev B := AddCommGrpCat.{0}
local instance : HasDerivedCategory A := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _
private abbrev H := DerivedCategory.Plus.homologyFunctor A 1
private abbrev L := (sheafForget X).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f).obj (fieldConstantSheaf ℂ Z))
private abbrev S := (DerivedCategory.Plus.singleFunctor A 1).obj L
private abbrev T := witnessRegularLocalizationTriangle
private abbrev U := witnessRegularLocalizationOpen
private abbrev P := relativeCohomologyPresheaf (ModuleCat.of ℂ ℂ) X (U : Set X) 2
private abbrev Γ : A ⥤ B := Sheaf.Γ (Opens.grothendieckTopology X) B

local instance : Γ.Additive := (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive

variable (R : Triangle (DerivedCategory.Plus A)) (hR : R ∈ distTriang _)
  (h₁ : R.obj₃.IsLE 1) (h₂ : Epi (H.map R.mor₂))
  (a : R.obj₁ ⟶ T.obj₁) (b : R.obj₂ ⟶ T.obj₂) (c : R.obj₃ ⟶ S)
  (θ : P.obj (op ⊤)) (hθ : ∀ y : Z, P.germ ⊤ (f y) (by trivial) θ ≠ 0)

include hR h₁ h₂ in
/-- After normalizing against the actual positive relative class, the
comparison of residue and complement boundary holds already in the
derived category of the original regular pair. -/
theorem witnessRegularBoundaryMorphismFromStalks
    (hab : R.mor₁ ≫ b = a ≫ T.mor₁)
    (hbc : H.map R.mor₂ ≫ H.map (c ≫ (witnessRegularLocalizationOrientation θ hθ).hom) =
      H.map b ≫ H.map T.mor₂) :
    R.mor₂ ≫ (c ≫ (witnessRegularLocalizationOrientation θ hθ).hom) = b ≫ T.mor₂ := by
  let : R.obj₃.IsLE 1 := h₁
  let : Epi (H.map R.mor₂) := h₂
  let : T.obj₃.IsLE 1 := witnessRegularLocalization_pure.1
  let : T.obj₃.IsGE 1 := witnessRegularLocalization_pure.2
  let o := (witnessRegularLocalizationOrientation θ hθ).hom
  have hT : T ∈ distTriang _ := ordinaryLocalizationTriangle_distinguished X U
  obtain ⟨k,hka,hkb,hkc⟩ := exists_normalizedResidueTriangleComparison R T hR hT a b (c ≫ o) hab hbc
  rw [← hkc,← hkb,k.comm₂]

include hR h₁ h₂ in
/-- The same comparison on derived global sections, in every degree. -/
theorem witnessRegularBoundaryFromStalks
    (hab : R.mor₁ ≫ b = a ≫ T.mor₁)
    (hbc : H.map R.mor₂ ≫ H.map (c ≫ (witnessRegularLocalizationOrientation θ hθ).hom) =
      H.map b ≫ H.map T.mor₂) (n : ℤ) :
    let G := Γ.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n
    G.map R.mor₂ ≫ G.map c ≫ G.map (witnessRegularLocalizationOrientation θ hθ).hom =
      G.map b ≫ G.map T.mor₂ := by
  intro G
  simpa only [G.map_comp] using congrArg G.map
    (witnessRegularBoundaryMorphismFromStalks R hR h₁ h₂ a b c θ hθ hab hbc)

#print axioms witnessRegularBoundaryMorphismFromStalks
#print axioms witnessRegularBoundaryFromStalks

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
