import MumfordUpstream.CartierStrictToRelaxedAwayIso
import MumfordUpstream.CubicWitnessCompactLogToRelaxed
import MumfordUpstream.CubicWitnessRelaxedComplementRestriction
import MumfordUpstream.ModuleRestrictionUnderlying

/-! The actual compact residue cochain morphism is objectwise an
isomorphism over the common open, in both of its nonzero degrees. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.TwoTermResidueSequence
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6200000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev Y : Over complexBase := Over.mk (witnessModificationStructure h₀ h₁ hA hdet D hD)
private abbrev i := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev E := compactCubicExceptionalIdeal h₀ h₁ hA hdet D hD
private abbrev V := witnessModificationComplementOpen h₀ h₁ hA hdet D hD
private abbrev hE := witnessCompactExceptionalIdeal_isInvertible h₀ h₁ hA hdet D hD
private abbrev hI := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev hT := witnessCompactCrossingIdeal_isInvertible h₀ h₁ hA hdet D hD
  (hI h₀ h₁ hA hdet D hD hForm)

local instance witnessStrictRelaxedAwayClosed : IsClosedImmersion (i h₀ h₁ hA hdet D hD) :=
  inferInstanceAs (IsClosedImmersion (witnessGlobalStrictParameter h₀ h₁ hA hdet D hD).imageι)

private abbrev hB := CartierResidueChart.relaxed_isBasis
  (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD) (E := E h₀ h₁ hA hdet D hD)
  (witnessResidueBasis h₀ h₁ hA hdet D hD hForm)

private theorem disjoint_of_schemeKernel {X Z : Scheme.{0}} (j : X ⟶ Z) (W : Z.Opens)
    (h : ∀ x : j.ker.subscheme, j.ker.subschemeι x ∉ W) (x : X) : j x ∉ W := by
  let e : X ⟶ j.ker.subscheme := j.toImage
  have he := congrArg (fun m : X ⟶ Z => m x) j.toImage_imageι
  rw [Scheme.Hom.comp_apply] at he
  change j.ker.subschemeι (e x) = j x at he
  rw [← he]
  exact h (e x)

private theorem strict_disjoint :
    ∀ x : witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD,
      (i h₀ h₁ hA hdet D hD) x ∉ V h₀ h₁ hA hdet D hD :=
  disjoint_of_schemeKernel (i h₀ h₁ hA hdet D hD) (V h₀ h₁ hA hdet D hD)
    (witnessStrictIdeal_disjoint_commonComplement h₀ h₁ hA hdet D hD)

include hForm in
private theorem strict_kernel_isInvertible :
    OAI.AlgebraicGeometry.SheafCohomology.Projective.Invertible.Scheme.Modules.IsInvertible
      (OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.SchemeIdealModule.BundleCycles.schemeIdealModule
        (i h₀ h₁ hA hdet D hD).ker.subschemeι) := by
  apply cartierIdealModule_isInvertible
  intro x
  obtain ⟨U,hx,t,ht,hU⟩ := hI h₀ h₁ hA hdet D hD hForm x
  refine ⟨U,hx,t,ht,?_⟩
  rwa [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_apply]

theorem witnessCompactResidueToRelaxedFour_restrict_isIso :
    IsIso ((Scheme.Modules.restrictFunctor (V h₀ h₁ hA hdet D hD).ι).map
      (strictLogToRelaxedFour (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
        (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD) (hT h₀ h₁ hA hdet D hD hForm)
        (hB h₀ h₁ hA hdet D hD hForm))) := by
  let : Smooth (Y h₀ h₁ hA hdet D hD).hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact strictLogToRelaxedFour_restrict_isIso (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD)
    (strict_kernel_isInvertible h₀ h₁ hA hdet D hD hForm) (hT h₀ h₁ hA hdet D hD hForm)
    (hB h₀ h₁ hA hdet D hD hForm) (V h₀ h₁ hA hdet D hD) (strict_disjoint h₀ h₁ hA hdet D hD)

theorem witnessCompactResidueToRelaxedFive_restrict_isIso :
    IsIso ((Scheme.Modules.restrictFunctor (V h₀ h₁ hA hdet D hD).ι).map
      (strictLogToRelaxedFive (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
        (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD) (hT h₀ h₁ hA hdet D hD hForm)
        (hB h₀ h₁ hA hdet D hD hForm))) := by
  let : Smooth (Y h₀ h₁ hA hdet D hD).hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact strictLogToRelaxedFive_restrict_isIso (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD)
    (strict_kernel_isInvertible h₀ h₁ hA hdet D hD hForm) (hT h₀ h₁ hA hdet D hD hForm)
    (hB h₀ h₁ hA hdet D hD hForm) (V h₀ h₁ hA hdet D hD) (strict_disjoint h₀ h₁ hA hdet D hD)

theorem witnessCompactResidueToRelaxed_commonOpen_f_isIso (k : ℤ) :
    let R := (V h₀ h₁ hA hdet D hD).isOpenEmbedding.sheafPullback AddCommGrpCat.{0}
    IsIso (R.map (((CochainComplex.Plus.ι _).map
      (witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm)).f k)) := by
  let W := V h₀ h₁ hA hdet D hD
  let R := W.isOpenEmbedding.sheafPullback AddCommGrpCat.{0}
  let : R.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_iso (W.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{0})
  let F := SheafOfModules.toSheaf (Y h₀ h₁ hA hdet D hD).left.ringCatSheaf
  let e := eqToHom (witnessCompactResidueTwoTermSequence_X₂ h₀ h₁ hA hdet D hD hForm)
  let I := CochainComplex.Plus.ι (TopCat.Sheaf AddCommGrpCat.{0} (Y h₀ h₁ hA hdet D hD).left)
  let a := strictLogToRelaxedFour (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD) (hT h₀ h₁ hA hdet D hD hForm)
    (hB h₀ h₁ hA hdet D hD hForm)
  let b := strictLogToRelaxedFive (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD) (hT h₀ h₁ hA hdet D hD hForm)
    (hB h₀ h₁ hA hdet D hD hForm)
  let h := strictLogToRelaxed_comm (Y := Y h₀ h₁ hA hdet D hD) (i := i h₀ h₁ hA hdet D hD)
    (E := E h₀ h₁ hA hdet D hD) (hE h₀ h₁ hA hdet D hD) (hT h₀ h₁ hA hdet D hD hForm)
    (hB h₀ h₁ hA hdet D hD hForm)
  let A := I.map (twoTermHom (F.map a) (F.map b) h 5)
  have ha : IsIso (R.map (F.map a)) := sheafPullback_toSheaf_map_isIso W a
    (witnessCompactResidueToRelaxedFour_restrict_isIso h₀ h₁ hA hdet D hD hForm)
  have hb : IsIso (R.map (F.map b)) := sheafPullback_toSheaf_map_isIso W b
    (witnessCompactResidueToRelaxedFive_restrict_isIso h₀ h₁ hA hdet D hD hForm)
  let : IsIso (R.map (A.f k)) := twoTermHom_map_f_isIso R (F.map a) (F.map b) h 5 k ha hb
  change IsIso (R.map ((I.map (e ≫ twoTermHom (F.map a) (F.map b) h 5)).f k))
  rw [Functor.map_comp,HomologicalComplex.comp_f,Functor.map_comp]
  infer_instance

#print axioms witnessCompactResidueToRelaxedFour_restrict_isIso
#print axioms witnessCompactResidueToRelaxedFive_restrict_isIso
#print axioms witnessCompactResidueToRelaxed_commonOpen_f_isIso

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
