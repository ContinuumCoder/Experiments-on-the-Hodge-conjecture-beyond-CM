import MumfordUpstream.CubicWitnessRationalRegularTransport
import MumfordUpstream.CubicWitnessOriginalFullPoleBetti
import MumfordUpstream.CubicWitnessRegularComplementHomeomorphism
import MumfordUpstream.ComplexRelativeOpenSource

/-! The ordinary boundary on the top open of the scheme-point pair is
the same ordinary boundary on the original topological regular pair. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open CategoryTheory TopologicalSpace
open CubicAmbientTopology CubicRegularAmbient CubicProjectiveTopology CubicAlgebraicAmbient RelativeSupportPullback
open MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev W := ambientRegularTop
private abbrev Y := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev D := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
private abbrev O := schemeComplexPointsFunctor.obj witnessOriginalComplementOver
private abbrev t := Opens.inclusionTopIso Y
private abbrev e : W ≅ Y := TopCat.isoOfHomeo witnessRegularAmbientPointHomeomorph
private abbrev V := ambientRegularOpen.inclusion' ⁻¹' (ambientComplement : Set ambientTop)
private abbrev U := (witnessRegularLocalizationOpen : Set Y)
private abbrev Ytop := TopCat.of (⊤ : Opens Y)
private abbrev Dtop := TopCat.of (⊤ : Opens D)
private abbrev Utop := relativeOpenSubspace U (⊤ : Opens Y)
private abbrev p : O ≅ TopCat.of (↥V) := TopCat.isoOfHomeo witnessOriginalRegularTopologicalComplement
private abbrev UtoV : Set.MapsTo e.inv U V := by
  intro x hx
  have h : witnessRegularAmbientPointHomeomorph (e.inv x) ∈ U := by
    rwa [show witnessRegularAmbientPointHomeomorph (e.inv x) = x from
      witnessRegularAmbientPointHomeomorph.apply_symm_apply x]
  change witnessRegularAmbientPointHomeomorph.symm x ∈ V
  let V₀ : Set W := witnessRegularAmbientPointHomeomorph ⁻¹'
    (Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion))ᶜ
  have ht : V₀ = V := witnessRegularAmbientPointHomeomorph_complement
  rw [← ht]
  exact h
private abbrev topToU : Set.MapsTo t.hom Utop U := fun _ hx => hx
private abbrev g₀ := subspaceMap e.inv UtoV
private abbrev g₁ := subspaceMap t.hom topToU

/-- The original algebraic complement, mapped from the open complement
in the top-open presentation of the scheme points. -/
def witnessRegularSchemeTopComplementMap : TopCat.of Utop ⟶ O :=
  g₁ ≫ g₀ ≫ p.inv

private theorem opensCongr_coe {X : TopCat.{0}} {B C : Opens X} (h : B = C) (x : B) :
    (show C from (eqToHom (congrArg (fun V : Opens X => TopCat.of V) h)) x).val = x.val := by
  subst C
  rfl

private theorem relativeTopComplementMap_coe (X : TopCat.{0}) (V : Opens X) (x : V) :
    ((relativeTopComplementMap X V) x).val.val = x.val := by
  unfold relativeTopComplementMap
  rw [ConcreteCategory.comp_apply]
  change (show ↥((⊤ : Opens X) ⊓ V) from
    (eqToHom (congrArg (fun V : Opens X => TopCat.of V) (top_inf_eq V).symm)) x).val = x.val
  exact opensCongr_coe (top_inf_eq V).symm x

/-- The two descriptions of the ordinary complement induce the same
map from the nested relative open to the original smooth scheme. -/
theorem witnessRegularSchemeTopComplementMap_comp :
    relativeTopComplementMap Y witnessRegularLocalizationOpen ≫ witnessRegularSchemeTopComplementMap =
      (TopCat.isoOfHomeo witnessRegularComplementPointHomeomorphism).inv := by
  let g := relativeTopComplementMap Y witnessRegularLocalizationOpen
  let f := schemeComplexPoints.map witnessOriginalComplementInRegular
  let k := witnessRegularComplementPointHomeomorphism
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  let z := (g₀ (g₁ (g x)))
  let w : ambientComplement := ⟨z.val.val,z.property⟩
  have hz : (z : W) = witnessRegularAmbientPointHomeomorph.symm (g x).val.val := rfl
  have h : f (witnessOriginalComplementHomeomorph w) =
      witnessRegularAmbientPointHomeomorph z.val := witnessOriginalComplementInRegular_points w
  apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion witnessOriginalComplementInRegular).injective
  change f (witnessOriginalComplementHomeomorph w) = f (k.symm x)
  rw [h,hz,witnessRegularAmbientPointHomeomorph.apply_symm_apply]
  exact (relativeTopComplementMap_coe Y witnessRegularLocalizationOpen x).trans
    ((congrArg Subtype.val (k.apply_symm_apply x)).symm.trans
      (witnessRegularComplementPointHomeomorphism_apply _))

theorem witnessRegularBoundary_fromSchemeTop
    (T : Basic.singularCohomology C Dtop 4 →ₗ[ℂ] relativeSingularCohomology C Ytop Utop 6)
    (a : Basic.singularCohomology C O 5) (b : Basic.singularCohomology C D 4) (c : ℂ)
    (h : relativeCohomologyConnecting C Ytop Utop 5
      (Functor.singularCohomologyPullback C witnessRegularSchemeTopComplementMap 5 a) =
        c • T (Functor.singularCohomologyPullback C (Opens.inclusionTopIso D).hom 4 b)) :
    relativeCohomologyConnecting C W V 5 (Functor.singularCohomologyPullback C p.inv 5 a) =
      c • witnessRegularResidueFromTop T b := by
  let α := Functor.singularCohomologyPullback C p.inv 5 a
  let β := Functor.singularCohomologyPullback C g₀ 5 α
  let γ := Functor.singularCohomologyPullback C g₁ 5 β
  let Z := relativeCohomologyConnecting C W V 5 α
  let q := witnessRegularAmbientSchemeRelativeIso ℂ 6
  let r := relativeCohomologyPresheafTopIso C Y U 6
  have h₀ : q.hom Z = relativeCohomologyConnecting C Y U 5 β := by
    exact ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C e.inv UtoV 5) α
  have h₁ : r.inv (relativeCohomologyConnecting C Y U 5 β) =
      relativeCohomologyConnecting C Ytop Utop 5 γ := by
    exact ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C t.hom topToU 5) β
  have hγ : γ = Functor.singularCohomologyPullback C witnessRegularSchemeTopComplementMap 5 a := by
    change (Functor.singularCohomologyPullback C p.inv 5 ≫
      Functor.singularCohomologyPullback C g₀ 5 ≫ Functor.singularCohomologyPullback C g₁ 5) a = _
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp]
    rfl
  have h' : r.inv (q.hom Z) = c • T (Functor.singularCohomologyPullback C (Opens.inclusionTopIso D).hom 4 b) :=
    (congrArg r.inv h₀).trans (h₁.trans
      ((congrArg (relativeCohomologyConnecting C Ytop Utop 5) hγ).trans h))
  have hs := congrArg (fun x => q.inv (r.hom x)) h'
  change Z = c • q.inv (r.hom (T (Functor.singularCohomologyPullback C (Opens.inclusionTopIso D).hom 4 b)))
  simpa only [r.inv_hom_id_apply,q.hom_inv_id_apply,map_smul] using hs

#print axioms witnessRegularBoundary_fromSchemeTop

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
