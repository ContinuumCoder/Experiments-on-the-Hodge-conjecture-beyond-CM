import MumfordUpstream.HolomorphicConstantSections
import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution

/-! The native holomorphic complex contains the same standard constant
augmentation as the smooth de Rham complex. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicTopology.DeRham.Comparison.ConstantLocallyConstant
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

private abbrev C := ModuleCat.{0} ℂ
private abbrev T := TopCat.of M
private abbrev J := Opens.grothendieckTopology (T M)
private abbrev K := SheafComplex.sheafComplex E M
private abbrev l := SheafComplex.inclusionSheafMap E M
private abbrev S := SheafDeRham.manifoldDeRhamSheafComplex E M
private abbrev Z := DeRhamResolution.constantComplexSheafOn (T M)
private abbrev P := constantComplexPresheaf (T M)
private abbrev u := toSheafify (J M) (P M)

def holomorphicConstantToZeroSheaf : Z M ⟶ (K E M).X 0 :=
  ⟨sheafifyLift (J M) (constantToHolomorphicZeroPresheaf (E := E) (M := M))
    ((K E M).X 0).property⟩

theorem holomorphicConstantToZeroSheaf_unit :
    u M ≫ (holomorphicConstantToZeroSheaf E M).hom =
      constantToHolomorphicZeroPresheaf (E := E) (M := M) :=
  toSheafify_sheafifyLift _ _ _

theorem nativeHolomorphicConstantForm_smooth (V : Opens M) (a : ℂ) :
    LocalDescent.ambientHolomorphicInclusion V 0 (holomorphicConstantForm (E := E) (M := V) a) =
      OAI.Analysis.DifferentialForms.Manifold.LocallyConstant.locallyConstantToManifoldZeroForm E V
        (_root_.LocallyConstant.const V a) := by
  let k := IntrinsicOpenEquivalence.intrinsicOpenFormEquiv E V 0
  apply k.injective
  change k (k.symm (DeRhamComplex.inclusion E V 0 (holomorphicConstantForm a))) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Algebra.SmoothManifoldForm.ext
  intro x
  ext v
  rw [holomorphicConstantForm_apply,IntrinsicOpenEquivalence.intrinsicOpenFormEquiv_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    OAI.Analysis.DifferentialForms.Manifold.LocallyConstant.locallyConstantToManifoldZeroForm_apply]
  rfl

theorem holomorphicConstantToZeroSheaf_inclusion :
    holomorphicConstantToZeroSheaf E M ≫ (l E M).f 0 = DeRhamResolution.manifoldConstantToDeRham E M := by
  apply Sheaf.hom_ext
  refine sheafify_hom_ext (J M) (P := P M) _ _ ((S E M).X 0).property ?_
  change u M ≫ (holomorphicConstantToZeroSheaf E M).hom ≫ ((l E M).f 0).hom =
    u M ≫ (DeRhamResolution.constantComplexLocallyConstantIsoOn (T M)).hom.hom ≫
      (LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf E M).hom
  let A := constantToHolomorphicZeroPresheaf (E := E) (M := M)
  let B := constantToLocallyConstant (T M)
  let i := ((l E M).f 0).hom
  let k := (LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf E M).hom
  have ha : A ≫ i = B ≫ k := by
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro a
    have h := SheafSections.holomorphicSheafSectionIso_inclusion E M V.unop 0
      (holomorphicConstantForm (E := E) (M := V.unop) a)
    exact h.trans (nativeHolomorphicConstantForm_smooth E M V.unop a)
  have hb : u M ≫ (DeRhamResolution.constantComplexLocallyConstantIsoOn (T M)).hom.hom = B :=
    constantSheafLocallyConstantIso_fac (T M)
  calc
    _ = A ≫ i := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ i) (holomorphicConstantToZeroSheaf_unit E M))
    _ = B ≫ k := ha
    _ = _ := (congrArg (· ≫ k) hb.symm).trans (Category.assoc _ _ _)

#print axioms holomorphicConstantToZeroSheaf_inclusion

end
end MumfordUpstream.NativeHolomorphicSheafPullback
