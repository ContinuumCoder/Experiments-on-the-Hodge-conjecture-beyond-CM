import MumfordUpstream.CubicWitnessRegularAnalyticResidueCochains
import MumfordUpstream.CubicWitnessRegularResidueCoefficient
import MumfordUpstream.CartierRegularAdditionalDivisorInclusion
import MumfordUpstream.CartierLogOpenTargetIdeal

/-! The left coefficient of the actual analytic residue sequence is the
ordinary holomorphic exterior form, with its canonical log inclusion. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory
open CubicAlgebraicAmbient AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev I := i.ker
private abbrev E : Y.left.IdealSheafData := ⊤
private abbrev eI : I * E = I := Scheme.IdealSheafData.mul_top I
private abbrev hE := unitIdeal_isInvertible Y.left
private abbrev hI := witnessOriginalRegularLogBoundary_invertible
private abbrev hT := witnessRegularResidueTotal_isInvertible

local instance regularRowNonempty : Nonempty Y.left :=
  Nonempty.map i (inferInstance : Nonempty D.left)
local instance regularRowAmbientIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance regularRowIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left

private abbrev G := StructureMorphism.algebraicModuleHolomorphicAnalytification Y
private abbrev F := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)
private abbrev N (n : ℕ) := Analytification.Term.analytifiedExteriorHolomorphicIso Y n
private abbrev M (n : ℕ) := ModuleForget.holomorphicModuleSheafForgetIso
  (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y) n

private theorem regularToLog_idealIso {Z : Over complexBase} {J K : Z.left.IdealSheafData}
    (hJ : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι))
    (hK : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule K.subschemeι))
    (e : J = K) (n : ℕ) :
    regularToCartierLogModule Z J.subschemeι n hJ ≫ (cartierLogTargetIdealIso hJ hK e n).hom =
      regularToCartierLogModule Z K.subschemeι n hK := by
  subst K
  exact Category.comp_id _

private theorem algebraicFirstTerm (q : ℕ) :
    regularToCartierLogModule Y E.subschemeι (q+1) hE ≫
      cartierLogAdditionalDivisorInclusion hE hT (q+1) witnessRegularAdditionalBasis ≫
        (cartierLogTargetIdealIso hT hI eI (q+1)).hom =
      regularToCartierLogModule Y I.subschemeι (q+1) hI := by
  rw [← Category.assoc,cartierLogAdditionalDivisorInclusion_comp_regular]
  exact regularToLog_idealIso hT hI eI (q+1)

def witnessRegularResidueOrdinaryCoefficientIso (q : ℕ) :
    (analyticOrdinaryHolomorphicCochains Y).X (q+1) ≅
      F.obj (witnessRegularAnalyticResidueTerm q).X₁ := by
  let r := regularToCartierLogModule Y E.subschemeι (q+1) hE
  let : IsIso r := regularToCartierLogModule_unit_isIso Y (q+1) hE
  exact (M (q+1)).symm ≪≫ F.mapIso ((N (q+1)).symm ≪≫ G.mapIso (asIso r))

theorem witnessRegularResidueOrdinaryCoefficientIso_comp (q : ℕ) :
    (witnessRegularResidueOrdinaryCoefficientIso q).hom ≫ F.map (witnessRegularAnalyticResidueTerm q).f ≫
      F.map (witnessRegularResidueLogCoefficientIso q).hom =
    analyticCartierOrdinaryInclusionTerm I.subschemeι hI (q+1) := by
  let n := q+1
  let r := regularToCartierLogModule Y E.subschemeι n hE
  let f := cartierLogAdditionalDivisorInclusion hE hT n witnessRegularAdditionalBasis
  let e := (cartierLogTargetIdealIso hT hI eI n).hom
  change ((M n).inv ≫ F.map ((N n).inv ≫ G.map r)) ≫ F.map (G.map f) ≫ F.map (G.map e) = _
  have h := algebraicFirstTerm q
  simp only [Category.assoc, ← F.map_comp, ← G.map_comp] at *
  rw [h]
  rfl

#print axioms witnessRegularResidueOrdinaryCoefficientIso_comp

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
