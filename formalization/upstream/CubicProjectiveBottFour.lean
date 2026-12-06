import MumfordUpstream.CubicProjectiveTopForms
import MumfordUpstream.CubicProjectiveEuler
import MumfordUpstream.CubicProjectiveTwistFrameEvaluation
import MumfordUpstream.CubicProjectiveExteriorSectionsIso
import MumfordUpstream.CubicProjectiveFreeSectionDetection
import MumfordUpstream.CubicProjectiveContractionEval
import MumfordUpstream.CubicProjectiveCechAgreement
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.Presentations
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.IsoImage
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Local.ModuleIsomorphisms

/-! # The native identification `Ω⁴(3) ≅ 𝒪(-2)` on complex projective four-space -/

namespace MumfordUpstream.CubicProjectiveBottFour

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveKoszul CubicProjectiveForms CubicProjectiveVanishing
open CubicProjectiveEulerCharts CubicProjectiveAmbientCharts CubicProjectiveContractionEval
open CubicProjectiveExteriorSections CubicProjectiveExteriorSectionsIso CubicProjectiveTopForms
open CubicProjectiveFreeSections CubicProjectiveFreeSectionDetection CubicProjectiveCechAgreement
open CubicProjectiveTwistFrames CubicProjectiveTwistFrameEvaluation CubicProjectiveOpenTensorSections
open CubicProjectiveEuler CubicProjectiveTensorSectionLinear CubicProjectiveTensorUnit
open Mumford.ProjectiveTopVolume
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology OAI.AlgebraicGeometry.SheafCohomology.Projective
open Set.powersetCard

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : SymmetricCategory X.Modules := Monoidal.Scheme.Modules.symmetricCategory X

private abbrev chartTopIndex (i : Fin 5) := Set.powersetCard (ChartIndex i) 4

private def chartTopSupport (i : Fin 5) : chartTopIndex i := ofFinEmbEquiv (chartIndexOrdered i)

private theorem chartTopSupport_unique (i : Fin 5) (j : chartTopIndex i) : j = chartTopSupport i := by
  let e := Equiv.ofBijective (chartIndexOrdered i)
    ⟨(chartIndexOrdered i).injective, chartIndexOrdered_surjective i⟩
  have hcard : Fintype.card (ChartIndex i) = 4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin 4)
  have he (s : chartTopIndex i) : s.val = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [s.property, Finset.card_univ, hcard])
  exact Subtype.ext ((he j).trans (he (chartTopSupport i)).symm)

private abbrev topBasis (i : Fin 5) := (ambientChartKaehlerBasis i).exteriorPower 4

private theorem chartTopForm_eq_basis (i : Fin 5) :
    chartTopForm i = (-1 : ambientChartAlgebra i) ^ i.val • (topBasis i) (chartTopSupport i) := by
  change _ = (-1 : ambientChartAlgebra i) ^ i.val • (ambientChartKaehlerBasis i).exteriorPower 4 (chartTopSupport i)
  rw [chartTopForm, coordinateTopForm, exteriorPower.basis_apply]
  simp only [chartTopSupport, exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
  apply congrArg ((-1 : ambientChartAlgebra i) ^ i.val • ·)
  apply congrArg (exteriorPower.ιMulti (ambientChartAlgebra i) 4)
  funext p
  exact (ambientChartKaehlerBasis_apply i (chartIndexOrdered i p)).symm

private theorem chartTopForm_smul_bijective (i : Fin 5) :
    Function.Bijective (fun r : ambientChartAlgebra i => r • chartTopForm i) := by
  let A := ambientChartAlgebra i
  let s : A := (-1) ^ i.val
  let j := chartTopSupport i
  let B := topBasis i
  have hss : s * s = 1 := by
    unfold s
    rw [← mul_pow]
    simp
  have hcoef (r : A) : B.equivFun (r • chartTopForm i) j = r * s := by
    rw [chartTopForm_eq_basis, smul_smul, map_smul, Pi.smul_apply, Module.Basis.equivFun_self]
    simp [j, s, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · intro a b h
    have he := congrArg (fun w => B.equivFun w j) h
    rw [hcoef, hcoef] at he
    have hs := congrArg (· * s) he
    simpa only [mul_assoc, hss, mul_one] using hs
  · intro w
    refine ⟨B.equivFun w j * s, B.equivFun.injective ?_⟩
    funext k
    rw [chartTopSupport_unique i k, hcoef, mul_assoc, hss, mul_one]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem globalQuinticVolume_chart_bijective (i : Fin 5) :
    Function.Bijective ((sectionEvaluation projectiveFourSpace (chart i)).map globalQuinticVolume) := by
  let U := chart i
  let A := ambientChartAlgebra i
  let R := Γ(projectiveFourSpace, U)
  let g := ((sectionEvaluation projectiveFourSpace U).map globalQuinticVolume).hom
  let D := nativeExteriorSectionLinearMap projectiveFourOver 4 U
  let T := tensorSectionLinearLeft nativeFourForms quinticTwist U (twistFrameSection i 5)
  have hg : g (1 : A) = T (D (chartTopForm i)) := globalQuinticVolume_app i
  have h (x : A) : g x = T (D (x • chartTopForm i)) := by
    let r : R := x
    change g r = T (D (r • chartTopForm i))
    calc
      _ = g (r • (1 : R)) := congrArg g (mul_one r).symm
      _ = r • g (1 : R) := g.map_smul r _
      _ = r • T (D (chartTopForm i)) := congrArg (r • ·) hg
      _ = _ := ((congrArg T (D.map_smul r _)).trans (T.map_smul r _)).symm
  change Function.Bijective g
  exact (funext h).symm ▸ (tensorWithTwistFrame_bijective nativeFourForms i 5).comp
    ((projectiveChartNativeExteriorSection_bijective i 4).comp (chartTopForm_smul_bijective i))

private def quinticChartFrame (i : Fin 5) :
    nativeFourFormsQuinticTwist.restrict (chart i).ι ≅
      SheafOfModules.free (R := (chart i).toScheme.ringCatSheaf) (chartTopIndex i) := by
  let e := affineChartIso i
  let f := (chart i).ι
  let F := Scheme.Modules.restrictFunctor e.inv
  let K := SheafOfModules.free (R := (chartAffineOver i).left.ringCatSheaf) (chartTopIndex i)
  let M := nativeFourForms
  let eM : M.restrict f ≅ SheafOfModules.free (R := (chart i).toScheme.ringCatSheaf) (chartTopIndex i) :=
    (LineBundle.IsoImage.restrictFunctorInverseIso e.symm).symm.app (M.restrict f) ≪≫
      F.mapIso ((Scheme.Modules.restrictFunctorComp e.hom f).symm.app M) ≪≫
      F.mapIso (affineChartExteriorFrame i 4).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback e.inv).app K ≪≫ freePullbackIso e.inv (chartTopIndex i)
  exact restrictTensorSectionIso f M quinticTwist ≪≫
    (Iso.refl (M.restrict f) ⊗ᵢ
      TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 5) ≪≫
    tensorStructureUnitIso (M.restrict f) ≪≫ eM

set_option backward.isDefEq.respectTransparency false in
private theorem globalQuinticVolume_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (chart i).ι).map globalQuinticVolume) := by
  let U := chart i
  let f := U.ι
  let O := Line.Bundles.structureModule projectiveFourSpace
  let eO := (Scheme.Modules.restrictFunctorIsoPullback f).app O ≪≫
    Line.Bundles.structureModulePullbackIso f ≪≫ (Finite.Presentations.freeSingletonUnitIso U.toScheme.ringCatSheaf).symm
  let g := globalQuinticVolume
  classical
  apply (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback f) g).mp
  refine isIso_of_bijective_top_of_free_frames eO (quinticChartFrame i) _ ?_
  change Function.Bijective (g.val.app (op (U.ι ''ᵁ ⊤)))
  exact (congrArg (fun W : projectiveFourSpace.Opens => Function.Bijective (g.val.app (op W)))
    U.ι_image_top.symm).mp (globalQuinticVolume_chart_bijective i)

theorem globalQuinticVolume_isIso : IsIso globalQuinticVolume := by
  apply Local.ModuleIsomorphisms.moduleMap_isIso_of_locally
  intro x
  obtain ⟨i, hi⟩ := chartCover.exists_mem x
  exact ⟨chart i, hi, globalQuinticVolume_pullback_isIso i⟩

abbrev nativeFourFormsTwisted : projectiveFourSpace.Modules :=
  Invertible.Scheme.Modules.tensorObj nativeFourForms (projectiveFourSpaceTwist 3)

/-- The global normalized volume identifies the native twisted top-form sheaf
with the negative line bundle used in the paper's acyclicity calculation. -/
def nativeFourFormsTwisted_iso : projectiveFourSpaceTwist (-2) ≅ nativeFourFormsTwisted := by
  let : IsIso globalQuinticVolume := globalQuinticVolume_isIso
  let N := projectiveFourSpaceTwist (-2)
  let M := nativeFourForms
  let T := quinticTwist
  exact sourceIso.symm ≪≫ twist.mapIso (asIso globalQuinticVolume) ≪≫ (α_ N M T).symm ≪≫
    (BraidedCategory.braiding N M ⊗ᵢ Iso.refl T) ≪≫ α_ M N T ≪≫
    (Iso.refl M ⊗ᵢ TwistShiftIso.MvPolynomial.coordinateHyperplaneIdealModulePowerTensorPoleSheafPowerIsoOfLE
      (R := ℂ) (0 : Fin 5) 2 5 (by decide)) ≪≫
    TensorSections.monoidalTensorObjIso M (projectiveFourSpaceTwist 3)

theorem nativeFourFormsTwisted_acyclic (n : ℕ) :
    Subsingleton (AffineH.Projective.H nativeFourFormsTwisted n) := by
  let F := AffineH.Projective.zariskiFunctor projectiveFourSpace n
  let E := F.mapIso nativeFourFormsTwisted_iso
  let : Subsingleton (F.obj (projectiveFourSpaceTwist (-2))) := projectiveFourSpace_O_neg_two_acyclic n
  constructor
  intro x y
  exact (ConcreteCategory.bijective_of_isIso E.inv).1 (Subsingleton.elim (E.inv x) (E.inv y))

#print axioms globalQuinticVolume_isIso
#print axioms nativeFourFormsTwisted_iso
#print axioms nativeFourFormsTwisted_acyclic

end

end MumfordUpstream.CubicProjectiveBottFour
