import MumfordUpstream.AnalyticClosedChartResidueSections
import MumfordUpstream.AnalyticOrdinaryCartierResidueModule
import MumfordUpstream.AnalyticCartierPrincipalChartUnits
import MumfordUpstream.AnalyticClosedChartFormTransport
import MumfordUpstream.CartierCrossingPrincipalChart

/-! The actual analytic Cartier residue on the affine chart, including
the value on the canonical algebraic numerator sections. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential Module
open Mumford.Cubic MumfordUpstream.HolomorphicFreeModuleGenerators
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4100000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] sectionAlgebra

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D₀ : Scheme.{0}} (i : D₀ ⟶ Y.left) [IsClosedImmersion i] [IsIntegral D₀] [Smooth (i ≫ Y.hom)]

private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev j : X i ⟶ Y := Over.homMk i rfl
local instance principalChartDivisorIntegral : IsIntegral (X i).left := inferInstanceAs (IsIntegral D₀)
local instance principalChartDivisorSmooth : Smooth (X i).hom := inferInstanceAs (Smooth (i ≫ Y.hom))

private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev L (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev Ωₕ (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
private abbrev P {D Z : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
    [IsIntegral Z.left] [Smooth Z.hom] (k : D ⟶ Z) :=
  ModulePushforwardSquare.analyticHolomorphicModulePushforward k
private abbrev H := SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)

variable (hI : Inv i.ker) (hT : Inv (i.ker * ⊤)) (hD : Inv ((⊤ : Y.left.IdealSheafData).comap i))
  (hE : Inv (⊤ : Y.left.IdealSheafData))
  (hB : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := ⊤))))
  (hA : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y ⊤ i.ker => U.U.1)))

private abbrev β (q : ℕ) := (cartierLogTargetIdealIso hI hT (Scheme.IdealSheafData.mul_top i.ker).symm (q+1)).hom

/-- Read the principal log coefficient in ordinary holomorphic forms on the closed divisor. -/
def principalAnalyticCartierResidue (q : ℕ) :=
  (L Y).map (β i hI hT q) ≫
    analyticOrdinaryCartierResidueModule i hT hD q hB hE hA (Scheme.IdealSheafData.comap_top i)

theorem principalAnalyticCartierResidue_forget (q : ℕ) :
    H.map (principalAnalyticCartierResidue i hI hT hD hE hB hA q) ≫
      (analyticPushedOrdinaryFormForgetIso i q).hom =
    H.map ((L Y).map (β i hI hT q)) ≫ H.map (analyticCartierResidueSequenceOnStrict hT hD q hB hE hA).g ≫
      (analyticCartierResidueTermEmptyBoundaryRemoval i hT hD q hB hE hA (Scheme.IdealSheafData.comap_top i)).hom := by
  unfold principalAnalyticCartierResidue
  rw [Functor.map_comp, Category.assoc, analyticOrdinaryCartierResidueModule_forget]

variable (U : CartierCrossingSectionChart Y i ⊤)

private abbrev A := Γ(Y.left,U.U.1)
private abbrev Z := affineComplexScheme (A i U)
private abbrev B₀ := hypersurfaceRing U.c.g
private abbrev D := affineComplexScheme (B₀ i U)
private abbrev f := U.ambientOpenMap
private abbrev w := U.closedOpenMap
private abbrev k : D i U ⟶ Z i U := affinePrincipalDivisorMap (A i U) U.c.g

variable [IsIntegral (Z i U).left] [Smooth (Z i U).hom] [IsIntegral (D i U).left] [Smooth (D i U).hom]

private abbrev h := U.closedOpenMap_cartesian
private abbrev hI' := affineDivisorSchemeInclusion_invertible (A i U) U.c.g U.c.normalRegular
private abbrev e (q : ℕ) :=
  analyticCartierOpenChartIso (f i U) i.ker.subschemeι (affineDivisorSchemeInclusion (A i U) U.c.g)
    (q+1) hI (hI' i U) (cartierPrincipalOpenSectionIso U.principalChart hI (q+1))

/-- Read the residue on any analytic open of the affine chart. -/
abbrev principalAnalyticCartierResidueOnChart (q : ℕ) :=
  closedChartResidueSections (k i U) (w i U) (f i U) (j i) (h i U) (e i hI U q) q
    (principalAnalyticCartierResidue i hI hT hD hE hB hA q)

theorem principalAnalyticCartierResidueOnChart_apply (q : ℕ) (B : Opens (schemeComplexPoints (Z i U)))
    (a : ((L Y).obj (cartierLogModule Y i.ker.subschemeι (q+1) hI)).val.obj
      (op ((openImageFunctor (f i U)).obj B))) :
    principalAnalyticCartierResidueOnChart i hI hT hD hE hB hA U q B
       ((e i hI U q).hom.val.app (op B) a) =
    analyticClosedChartFormPullback (k i U) (w i U) (f i U) (j i) (h i U) B q
      ((principalAnalyticCartierResidue i hI hT hD hE hB hA q).val.app
        (op ((openImageFunctor (f i U)).obj B)) a) :=
  closedChartResidueSections_of_original (k i U) (w i U) (f i U) (j i) (h i U) (e i hI U q) q
    (principalAnalyticCartierResidue i hI hT hD hE hB hA q) B a

theorem principalAnalyticCartierResidueOnChart_unit (q : ℕ) (B : Opens (schemeComplexPoints (Z i U)))
    (hV : (openImageFunctor (f i U)).obj B ≤ Open.AffineIsoEvaluation.analyticOpen Y U.U.1)
    (t : logNumeratorLattice (K := ℂ) (q+1) U.c.g) :
    let V := (openImageFunctor (f i U)).obj B
    let a := analyticUnitOnZariskiOpen Y U.U.1 V hV (U.principalChart.sections hI (q+1) t)
    principalAnalyticCartierResidueOnChart i hI hT hD hE hB hA U q B
       (analyticUnitSectionOn (Z i U) B (affineLogNumeratorSection (A i U) (q+1) U.c.g U.c.normalRegular t)) =
    analyticClosedChartFormPullback (k i U) (w i U) (f i U) (j i) (h i U) B q
      ((principalAnalyticCartierResidue i hI hT hD hE hB hA q).val.app (op V) a) := by
  intro V a
  have hUnit := analyticCartierOpenChartSectionEquiv_principalUnit U.principalChart hI (q+1) B hV t
  let a₀ := (e i hI U q).hom.val.app (op B) a
  have hUnit' : a₀ = _ := hUnit
  let F := principalAnalyticCartierResidueOnChart i hI hT hD hE hB hA U q B
  exact (congrArg (fun z => F z) hUnit'.symm).trans
    (principalAnalyticCartierResidueOnChart_apply i hI hT hD hE hB hA U q B a)

#print axioms principalAnalyticCartierResidue_forget
#print axioms principalAnalyticCartierResidueOnChart_apply
#print axioms principalAnalyticCartierResidueOnChart_unit

theorem principalAnalyticCartierResidueOnChart_restrict (q : ℕ)
    {B B' : Opens (schemeComplexPoints (Z i U))} (p : B ⟶ B')
    (a : ((L (Z i U)).obj (affineCartierLogModule (A i U) (q+1) U.c.g U.c.normalRegular)).val.obj (op B')) :
    let a' := ((L (Z i U)).obj (affineCartierLogModule (A i U) (q+1) U.c.g U.c.normalRegular)).val.map p.op a
    let p' := (Opens.map (schemeComplexPointsFunctor.map (k i U))).map p
    principalAnalyticCartierResidueOnChart i hI hT hD hE hB hA U q B a' =
      (Ωₕ (D i U) q).val.map p'.op (principalAnalyticCartierResidueOnChart i hI hT hD hE hB hA U q B' a) := by
  have hp : homOfLE p.le = p := Subsingleton.elim _ _
  have he := closedChartResidueSections_restrict (k i U) (w i U) (f i U) (j i) (h i U) (e i hI U q) q
    (principalAnalyticCartierResidue i hI hT hD hE hB hA q) p.le a
  rw [hp] at he
  exact he

theorem principalAnalyticCartierResidueOnChart_scalar (q : ℕ)
    (B : Opens (schemeComplexPoints (Z i U)))
    (c : C^∞⟮𝓘(ℂ,RegularSmoothness.NativeModel (Z i U)), B; 𝓘(ℂ), ℂ⟯)
    (a : ((L (Z i U)).obj (affineCartierLogModule (A i U) (q+1) U.c.g U.c.normalRegular)).val.obj (op B)) :
    ∃ c' : C^∞⟮𝓘(ℂ,RegularSmoothness.NativeModel (D i U)), preimageOpen (k i U) B; 𝓘(ℂ), ℂ⟯,
      principalAnalyticCartierResidueOnChart i hI hT hD hE hB hA U q B (c • a) =
        c' • principalAnalyticCartierResidueOnChart i hI hT hD hE hB hA U q B a ∧
      ∀ (z : preimageOpen (k i U) B),
        c' z = c ⟨schemeComplexPoints.map (k i U) z.val,z.property⟩ :=
  ⟨_,closedChartResidueSections_smul (k i U) (w i U) (f i U) (j i) (h i U) (e i hI U q) q
    (principalAnalyticCartierResidue i hI hT hD hE hB hA q) B c a,
    closedChartResidueSections_scalar_apply (k i U) (w i U) (f i U) (j i) (h i U) B c⟩

#print axioms principalAnalyticCartierResidueOnChart_restrict
#print axioms principalAnalyticCartierResidueOnChart_scalar

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
