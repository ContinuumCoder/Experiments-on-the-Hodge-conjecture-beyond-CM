import MumfordUpstream.AnalyticFiniteFreeStalkImage
import MumfordUpstream.AnalyticAffineCartierNumeratorKernel

/-! The analytification unit of each algebraic exterior section
realizes to its native holomorphic representative on every analytic open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.AffineNativeForms
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev h (q : ℕ) := Analytification.Term.analytifiedExteriorHolomorphicIso X q
private abbrev K (q : ℕ) := exteriorModuleSheaf X q
private abbrev H (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev R := StructureMorphism.holomorphicModuleDirectImage X
private abbrev adj := StructureMorphism.holomorphicModuleAnalytificationAdjunction X

/-- The literal holomorphic realization of a global algebraic exterior
section, restricted to an arbitrary analytic open. -/
def nativeExteriorRealizationOn (V : Opens (schemeComplexPoints X)) (q : ℕ)
    (a : (K X q).val.obj (op ⊤)) : (H X q).val.obj (op V) :=
  (H X q).val.map (homOfLE (show V ≤ ⊤ from le_top)).op
    ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q).app ⊤ a)

theorem analytifiedExteriorHolomorphicIso_apply_unitOn (V : Opens (schemeComplexPoints X)) (q : ℕ)
    (a : (K X q).val.obj (op ⊤)) :
    (h X q).hom.val.app (op V) (analyticUnitSectionOn X V a) = nativeExteriorRealizationOn X V q a := by
  let f := (h X q).hom
  let r : op (⊤ : Opens (schemeComplexPoints X)) ⟶ op V := (homOfLE (show V ≤ ⊤ from le_top)).op
  let a₀ := ((adj X).unit.app (K X q)).val.app (op ⊤) a
  have hTop : f.val.app (op ⊤) a₀ = (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q).app ⊤ a := by
    have hs : (adj X).unit.app (K X q) ≫ (R X).map f = AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q :=
      ((adj X).homEquiv_unit _ _ f).symm.trans
        (AnalytifiedForm.analytifiedExteriorToHolomorphicModuleMap_adjunction X q)
    exact congrArg (fun m => m.val.app (op ⊤) a) hs
  exact (PresheafOfModules.naturality_apply f.val r a₀).trans (congrArg ((H X q).val.map r) hTop)

variable (A : Type) [CommRing A] [Algebra ℂ A] (g : A) [IsIntegral (affineOver A).left] [Smooth (affineOver A).hom]

/-- At an analytic open of an affine principal chart, the actual
analytified Cartier numerator of a realized algebraic log section
is the literal native realization of its algebraic numerator. -/
theorem affineAnalyticCartierNumerator_apply_unitOn (V : Opens (schemeComplexPoints (affineOver A)))
    (q : ℕ) (hg : IsRegular g) (w : Mumford.Cubic.logNumeratorLattice (K := ℂ) q g) :
    (affineAnalyticCartierNumerator A g q hg).val.app (op V)
        (analyticUnitSectionOn (affineOver A) V (affineLogNumeratorSection A q g hg w)) =
      nativeExteriorRealizationOn (affineOver A) V q
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (affineOver A).left.ringCatSheaf.obj)).unit.app
          (exteriorModulePresheaf (affineOver A) q)).app (op ⊤)
          ((affineTopLogNumeratorEquiv A q g).symm w).val) := by
  let X := affineOver A
  let f := affineCartierLogNumeratorEmbedding A q g hg
  let w₀ := affineLogNumeratorSection A q g hg w
  have hn := analyticUnitSectionOn_naturality X f V w₀
  change (h X q).hom.val.app (op V) (((L X).map f).val.app (op V) (analyticUnitSectionOn X V w₀)) = _
  rw [hn,analytifiedExteriorHolomorphicIso_apply_unitOn]
  exact congrArg (nativeExteriorRealizationOn X V q) (affineCartierLogNumeratorEmbedding_apply A q g hg w)

#print axioms analytifiedExteriorHolomorphicIso_apply_unitOn
#print axioms affineAnalyticCartierNumerator_apply_unitOn

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
