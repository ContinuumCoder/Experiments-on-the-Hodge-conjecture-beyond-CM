import MumfordUpstream.CubicWitnessRegularAdditiveOrientation
import MumfordUpstream.OrdinaryLocalizationOrientationShift
import MumfordUpstream.PureDerivedPullback
import MumfordUpstream.RegularOrientationBettiTargetNormalization

/-! The orientation in the regular Gaussian localization triangle
is the shift of the actual additive supported orientation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open CubicAmbientSeparation
open Mumford.SingleDegreeNormalization
open MumfordUpstream.ComplexRegularSupportLine MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.ComplexLocalizationPurity MumfordUpstream.PureDerivedPullback
open MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8100000

private abbrev Y := witnessRegularAmbientOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev Z := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
private abbrev f : Z ⟶ T := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev U := witnessRegularLocalizationOpen
private abbrev C := ModuleCat.{0} ℂ
private abbrev A := T.Sheaf AddCommGrpCat.{0}
private abbrev k := ModuleCat.of ℂ ℂ
private abbrev L := (sheafForget T).obj ((TopCat.Sheaf.pushforward C f).obj (fieldConstantSheaf ℂ Z))
private abbrev P := relativeCohomologyPresheaf k T (U : Set T) 2
private abbrev B := AddCommGrpCat.{0}
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T

local instance : HasDerivedCategory A := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _
local instance comparisonGlobalAdditive : Γ.Additive := ⟨by intros; rfl⟩

private abbrev G (n : ℤ) := Γ.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B n
open CubicAlgebraicAmbient in
local instance comparisonAmbientIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance comparisonAmbientNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance comparisonRegularIntegral : IsIntegral Y.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance comparisonAmbientMetrizable : MetrizableSpace T := by
  let : MetrizableSpace CubicAmbientTopology.CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance comparisonAmbientLocallyContractible : StronglyLocallyContractibleSpace T :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace
    (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y)

private theorem f_closed : IsClosedEmbedding f :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor A n
private abbrev L₁ := (DerivedCategory.Plus.singleFunctor A 1).obj L
private abbrev T₁ := witnessRegularLocalizationTriangle.obj₃

private theorem witnessRegularLocalizationOrientation_eq_unshifted_h1 (θ : P.obj (op ⊤))
    (hθ : ∀ y : Z, P.germ ⊤ (f y) (by trivial) θ ≠ 0) :
    (H 1).map (witnessRegularLocalizationOrientation θ hθ).hom =
      (H 1).map (ordinaryLocalizationOrientationOfUnshifted U L (witnessRegularAdditiveUnshiftedOrientation θ hθ)).hom := by
  let b := witnessRegularAdditiveUnshiftedOrientation θ hθ
  let o := ordinaryLocalizationOrientationOfUnshifted U L b
  let d := (ordinaryLocalizationDegreeOneIso T U).hom
  let a := (singleCohomologyIso A 1).inv.app L
  have h := witnessRegularLocalizationOrientation_homology θ hθ
  have h₀ := ordinaryLocalizationOrientationOfUnshifted_homology U L b
  have h₁ := regularComplexAdditiveUnshiftedOrientation_homology f f_closed U rfl
    exists_witnessRegularNormalPair θ hθ
  have hcomp : a ≫ (H 1).map o.hom ≫ d = _ := h₀.trans h₁
  apply (cancel_epi a).mp
  apply (cancel_mono d).mp
  simp only [Category.assoc]
  exact h.trans hcomp.symm

/-- The cycle-normalized orientation before shifting support has precisely
the residue normalization in the actual ordinary localization triangle. -/
theorem witnessRegularLocalizationOrientation_eq_unshifted (θ : P.obj (op ⊤))
    (hθ : ∀ y : Z, P.germ ⊤ (f y) (by trivial) θ ≠ 0) :
    witnessRegularLocalizationOrientation θ hθ =
      ordinaryLocalizationOrientationOfUnshifted U L (witnessRegularAdditiveUnshiftedOrientation θ hθ) := by
  let h := witnessRegularLocalization_pure
  let : witnessRegularLocalizationTriangle.obj₃.IsLE 1 := h.1
  let : witnessRegularLocalizationTriangle.obj₃.IsGE 1 := h.2
  apply Iso.ext
  exact pureDerived_hom_ext (A := L₁) (B := T₁) 1
    (witnessRegularLocalizationOrientation_eq_unshifted_h1 θ hθ)

#print axioms witnessRegularLocalizationOrientation_eq_unshifted

/-- In ordinary relative cohomology the degree-five logarithmic boundary
uses the same orientation as the unshifted degree-six cochain readout. -/
theorem witnessRegularLocalizationOrientation_relative_global (θ : P.obj (op ⊤))
    (hθ : ∀ y : Z, P.germ ⊤ (f y) (by trivial) θ ≠ 0) :
    (G 5).map (witnessRegularLocalizationOrientation θ hθ).hom ≫
      (relativeBettiToOrdinaryLocalizationGlobal T U 5).inv =
    (ordinaryLocalizationClosedLineShift L 5).hom ≫
      (G 6).map (witnessRegularAdditiveUnshiftedOrientation θ hθ).hom ≫
      (relativeBettiToAdditiveNormalTarget T U).inv := by
  let b := witnessRegularAdditiveUnshiftedOrientation θ hθ
  let B₀ := relativeBettiToAdditiveNormalTarget T U
  let s := ordinaryLocalizationGlobalShiftIso T U 5
  let q := relativeBettiToOrdinaryLocalizationGlobal T U 5
  have hq : q = B₀ ≪≫ s.symm := by
    apply Iso.ext
    rw [show B₀ = _ from relativeBettiToAdditiveNormalTarget_eq T U]
    simp only [q,s,relativeBettiToOrdinaryLocalizationGlobal,Iso.trans_hom,eqToIso.hom,
      Iso.symm_hom,Category.assoc]
    erw [eqToHom_refl,Category.id_comp]
    rfl
  have hB : q.inv = s.hom ≫ B₀.inv := congrArg Iso.inv hq
  rw [witnessRegularLocalizationOrientation_eq_unshifted θ hθ]
  erw [hB, ← Category.assoc, ordinaryLocalizationOrientationOfUnshifted_global,Category.assoc]

#print axioms witnessRegularLocalizationOrientation_relative_global

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
