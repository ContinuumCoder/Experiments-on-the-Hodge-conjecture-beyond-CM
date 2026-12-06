import MumfordUpstream.CubicAmbientCartier
import MumfordUpstream.CubicAlgebraicPoleLine
import MumfordUpstream.CubicAmbientFourFormCech
import MumfordUpstream.CubicProjectiveSimplePoleVanishing
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealPullbackIso

/-! # Acyclicity of the native simple-pole sheaf on the compact cubic ambient scheme -/

namespace MumfordUpstream.CubicAmbientSimplePoleVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial Opposite
open CubicAlgebraicAmbient CubicAlgebraicDivisorCharts CubicAlgebraicDivisorOverlap CubicAlgebraicDivisorGlobal
open CubicAlgebraicOverlapEquations CubicAlgebraicPoleLine CubicAmbientFourFormCech CubicRelativeEuler
open CubicProjectiveOpenTensorSections CubicProjectiveSimplePoleLocalFrames CubicProjectiveSimplePoleVanishing
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Divisors.LineBundles OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : SymmetricCategory X.Modules := Monoidal.Scheme.Modules.symmetricCategory X

private abbrev Cartier {X D : Scheme.{0}} (f : D ⟶ X) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals f

private abbrev idealModule {X D : Scheme.{0}} (f : D ⟶ X) :=
  SchemeIdealModule.BundleCycles.schemeIdealModule f

private abbrev poleModule {X D : Scheme.{0}} (f : D ⟶ X) := Dual.Scheme.Modules.dualObj (idealModule f)

private def tensorEvaluationIso {X D : Scheme.{0}} (f : D ⟶ X) [QuasiCompact f] (h : Cartier f) :
    idealModule f ⊗ poleModule f ≅ Line.Bundles.structureModule X := by
  let L := OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.cartierIdealLineBundle f h
  let I := idealModule f
  let P := poleModule f
  have hI : Invertible.Scheme.Modules.IsInvertible I := by
    classical
    choose U hU frame using L.locallyTrivial
    refine ⟨X, U, top_unique (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩), ?_⟩
    intro x
    let e := Classical.choice (frame x)
    exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).symm.app I) ≪≫ e⟩
  exact TensorSections.monoidalTensorObjIso I P ≪≫ InvertibleEvaluation.Scheme.Modules.invertibleEvaluationIso hI

private def compareInverseFactors {X : Scheme.{0}} {I P Q : X.Modules}
    (a : I ⊗ P ≅ 𝟙_ X.Modules) (b : I ⊗ Q ≅ 𝟙_ X.Modules) : P ≅ Q :=
  (λ_ P).symm ≪≫ (b.symm ⊗ᵢ Iso.refl P) ≪≫ (BraidedCategory.braiding I Q ⊗ᵢ Iso.refl P) ≪≫
    α_ Q I P ≪≫ (Iso.refl Q ⊗ᵢ a) ≪≫ ρ_ Q

set_option backward.isDefEq.respectTransparency false in
private def poleRestrictionIso {X D X' D' : Scheme.{0}}
    (f : D ⟶ X) (f' : D' ⟶ X') (g : X' ⟶ X) (j : D' ⟶ D)
    [IsOpenImmersion g] [IsClosedImmersion f] [IsClosedImmersion f']
    (H : IsPullback f' j g f) (h : Cartier f) (h' : Cartier f') :
    (poleModule f).restrict g ≅ poleModule f' := by
  let I := idealModule f
  let P := poleModule f
  let J := idealModule f'
  let Q := poleModule f'
  let u := (TensorSections.monoidalUnitObjIso X').symm
  let c : I.restrict g ≅ J := ((Scheme.Modules.restrictFunctorIsoPullback g).app I) ≪≫
    OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealPullbackIso.BundleCycles.cartierIdealPullbackIso f f' g j H h h'
  let a : J ⊗ P.restrict g ≅ 𝟙_ X'.Modules := (c.symm ⊗ᵢ Iso.refl (P.restrict g)) ≪≫
    (restrictTensorSectionIso g I P).symm ≪≫ (Scheme.Modules.restrictFunctor g).mapIso (tensorEvaluationIso f h) ≪≫
    Scheme.Modules.restrictUnitIso g ≪≫ u
  exact compareInverseFactors a (tensorEvaluationIso f' h' ≪≫ u)

private def overlapClosedEmbedding (A : CubicCoefficients ℂ) :
    cubicChart (overlapCubicForm A) ⟶ cubicDivisorScheme A :=
  (infinityOverlapIsoCubicForm A).inv ≫ chartDivisorOverlapToChart A true ≫ divisorChartImmersion A true

private theorem overlapChart_isPullback (A : CubicCoefficients ℂ) :
    IsPullback (overlapClosedEmbedding A) (cubicChartImmersion (overlapCubicForm A))
      (cubicDivisorToAmbient A) overlapImmersion := by
  let J := infinityOverlapIsoCubicForm A
  let p₀ := chartDivisorOverlapInclusion A true
  let p₁ := cubicChartImmersion (overlapCubicForm A)
  have h₀ : J.inv ≫ p₀ = p₁ :=
    (congrArg (J.inv ≫ ·) (infinityOverlapIsoCubicForm_hom_inclusion A).symm).trans (J.inv_hom_id_assoc _)
  have H₀ : IsPullback J.inv p₁ p₀ (𝟙 puncturedBaseModel) :=
    IsPullback.of_horiz_isIso_mono ⟨h₀.trans (Category.comp_id p₁).symm⟩
  have H₁ := (chartDivisorOverlap_isPullback A true).flip.paste_horiz (divisorChart_isPullback A true)
  have H₂ := H₀.paste_horiz H₁
  simpa only [overlapClosedEmbedding, Category.id_comp, ambientOverlap_comm true] using H₂

/-- The algebraic fourth-form sheaf with simple poles on the compact cubic. -/
def algebraicSimplePoleFourForms (A : CubicCoefficients ℂ) :=
  ambientFourFormTwist (poleModule (cubicDivisorToAmbient A))

set_option backward.isDefEq.respectTransparency false in
/-- All Zariski cohomology groups of the actual simple-pole term vanish. -/
theorem algebraicSimplePoleFourForms_acyclic (A : CubicCoefficients ℂ) (n : ℕ) :
    Subsingleton (AffineH.Projective.H (algebraicSimplePoleFourForms A) n) := by
  have hp (j : Bool) :
      (poleModule (cubicDivisorToAmbient A)).restrict (chartImmersion j) ≅ relativeTwist chartBase 3 :=
    poleRestrictionIso (cubicDivisorToAmbient A) (chartDivisorInclusion A j)
      (chartImmersion j) (divisorChartImmersion A j) (divisorChart_isPullback A j).flip (globalCubicCartier A)
      (cubicChartImmersion_regularPrincipal (cubicChartForm A j) (cubicChartForm_ne_zero A j)) ≪≫
    cubicPoleModuleIso (cubicChartForm A j) (cubicChartForm_ne_zero A j)
  have ho : (poleModule (cubicDivisorToAmbient A)).restrict overlapImmersion ≅ relativeTwist overlapBase 3 :=
    poleRestrictionIso (cubicDivisorToAmbient A) (cubicChartImmersion (overlapCubicForm A))
      overlapImmersion (overlapClosedEmbedding A) (overlapChart_isPullback A).flip (globalCubicCartier A)
      (cubicChartImmersion_regularPrincipal (overlapCubicForm A) (overlapCubicForm_ne_zero A)) ≪≫
    cubicPoleModuleIso (overlapCubicForm A) (overlapCubicForm_ne_zero A)
  exact ambientFourFormTwist_acyclic_of_models (poleModule (cubicDivisorToAmbient A)) hp ho
    (absoluteFourFormsCubicTwist_acyclic affineFrames) (absoluteFourFormsCubicTwist_acyclic puncturedFrames) n

#print axioms algebraicSimplePoleFourForms_acyclic

end

end MumfordUpstream.CubicAmbientSimplePoleVanishing
