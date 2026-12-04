import MumfordUpstream.CubicLocalPoleIntegration
import MumfordUpstream.CubicPoleCochainStalk

/-! Local relative pole classes and the actual ambient cochain stalks. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set HomologicalComplex Opposite
open CategoryTheory.Limits
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeStalk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev A := (ambientComplement : Set ambientTop)
private abbrev P (n : ℕ) := relativeCohomologyPresheaf C ambientTop A n
private abbrev point := compactWitnessAmbientSingularPoint

/-- The open image in the actual compact ambient of an open in an affine chart. -/
def chartAmbientImage (a : AmbientChartIndex) (V : Opens AmbientModel) : Opens ambientTop :=
  ⟨ambientChartParametrization a '' (V : Set AmbientModel),
    (ambientChartParametrization_isOpenEmbedding a).isOpenMap _ V.isOpen⟩

private def chartImageEquiv (a : AmbientChartIndex) (V : Opens AmbientModel) :
    ↥V ≃ₜ ↥(chartAmbientImage a V) :=
  (ambientChartParametrization_isOpenEmbedding a).isEmbedding.homeomorphImage (V : Set AmbientModel)

private def chartImageIso (a : AmbientChartIndex) (V : Opens AmbientModel) :
    TopCat.of V ≅ TopCat.of (chartAmbientImage a V) :=
  TopCat.isoOfHomeo (chartImageEquiv a V)

private abbrev chartRemoved (a : AmbientChartIndex) (V : Opens AmbientModel) : Set V :=
  relativeOpenSubspace (affineComplement a : Set (TopCat.of AmbientModel)) V

private abbrev chartRelativeP (a : AmbientChartIndex) :=
  relativeCohomologyPresheaf C (TopCat.of AmbientModel)
    (affineComplement a : Set (TopCat.of AmbientModel)) 6

private theorem chartImage_inv_mapsTo (a : AmbientChartIndex) (V : Opens AmbientModel) :
    MapsTo (chartImageIso a V).inv (relativeOpenSubspace A (chartAmbientImage a V))
      (chartRemoved a V) := by
  let e := chartImageEquiv a V
  intro x hx
  change (e.symm x).val ∈ (affineComplement a : Set AmbientModel)
  rw [affineComplement_preimage, Set.mem_preimage]
  change (e (e.symm x)).val ∈ A
  rw [e.apply_symm_apply]
  exact hx

/-- From the local relative cohomology computed in a chart to the genuine
cohomology of the sheafified ambient relative cochain stalk at a witness point. -/
def chartRelativeClassToWitnessCochainStalk (i : Fin 2)
    (a : AmbientChartIndex) (V : Opens AmbientModel) (hV : point i ∈ chartAmbientImage a V) :
    relativeSingularCohomology C (TopCat.of V) (chartRemoved a V) 6 ⟶
      WitnessRelativeCochainPointStalk i :=
  relativeSingularCohomologyMap C (chartImageIso a V).inv (chartImage_inv_mapsTo a V) 6 ≫
    homologyMap (relativeSheafCochainGerm C ambientTop A (chartAmbientImage a V) (point i) hV) 6

private theorem relativeMap_congr {X Y : TopCat.{0}} {g h : X ⟶ Y} (e : g = h)
    {S : Set X} {T : Set Y} (hg : MapsTo g S T) (hh : MapsTo h S T) (n : ℕ) :
    relativeSingularCohomologyMap C g hg n = relativeSingularCohomologyMap C h hh n := by
  subst h
  rfl

theorem relativeTopIso_inv_restrict (W : Opens ambientTop) (n : ℕ) :
    (relativeCohomologyPresheafTopIso C ambientTop A n).inv ≫ (P n).map (homOfLE (le_top : W ≤ ⊤)).op =
      relativeSingularCohomologyMap C W.inclusion' (fun _ hx => hx) n := by
  let g := (Opens.inclusionTopIso ambientTop).hom
  let f := (Opens.toTopCat ambientTop).map (homOfLE (le_top : W ≤ ⊤))
  change relativeSingularCohomologyMap C g (fun _ hx => hx) n ≫
    relativeSingularCohomologyMap C f (fun _ hx => hx) n = _
  rw [relativeSingularCohomologyMap_comp]
  apply relativeMap_congr
  apply TopCat.ext
  intro x
  rfl

/-- Computing the relative class in a chart and then taking its genuine
ambient cochain germ agrees with first taking the ambient cochain germ. -/
theorem chartRelativeClassToWitnessCochainStalk_comp (i : Fin 2)
    (a : AmbientChartIndex) (V : Opens AmbientModel) (hV : point i ∈ chartAmbientImage a V) :
    relativeSingularCohomologyMap C (chartPairInclusion a V) (chartPairInclusion_mapsTo a V) 6 ≫
      chartRelativeClassToWitnessCochainStalk i a V hV =
    compactRelativeComplexPointCochainGerm i 6 (chartAmbientImage a V) hV := by
  let W := chartAmbientImage a V
  let G := homologyMap (relativeSheafCochainGerm C ambientTop A W (point i) hV) 6
  unfold chartRelativeClassToWitnessCochainStalk compactRelativeComplexPointCochainGerm
  simp only [← Category.assoc]
  apply congrArg (· ≫ G)
  rw [relativeSingularCohomologyMap_comp, relativeTopIso_inv_restrict]
  apply relativeMap_congr
  apply TopCat.ext
  intro x
  let e := chartImageEquiv a V
  change (e (e.symm x)).val = x.val
  rw [e.apply_symm_apply]

/-- The derivative of an actual simple-pole form contributes zero to
the actual cochain stalk at either singular point contained in its chart. -/
theorem chartDoublePoleDifferential_witnessGerm_eq_zero (i : Fin 2)
    (a : AmbientChartIndex) (V : Opens AmbientModel) (hV : point i ∈ chartAmbientImage a V)
    (η : Holomorphic.DeRhamComplex.forms AmbientModel V 4) :
    chartRelativeClassToWitnessCochainStalk i a V hV
      (chartHolomorphicTopClass a V (affinePoleOnOpen a 5 2 V (affinePoleDifferentialNumeratorOnOpen a 4 V η))) =
    0 := by
  rw [chartDoublePoleDifferential_relativeClass_eq_zero, map_zero]

/-- The genuine relative cochain germ of the global integrated pole
is computed by the localized holomorphic form and the chart map. -/
theorem witnessPoleCochainGerm_eq_chart (i : Fin 2) (a : AmbientChartIndex)
    (V : Opens AmbientModel) (hV : point i ∈ chartAmbientImage a V)
    (w : WitnessPoleHypercohomology5) :
    compactRelativeComplexPointCochainGerm i 6 (chartAmbientImage a V) hV (ambientPoleToRelativeBetti w) =
      chartRelativeClassToWitnessCochainStalk i a V hV
        (chartHolomorphicTopClass a V (witnessDoublePoleChartForm a V (witnessPoleHypercohomologyForm w))) := by
  let u := witnessPoleHypercohomologyForm w
  let g := compactRelativeComplexPointCochainGerm i 6 (chartAmbientImage a V) hV
  let c := chartRelativeClassToWitnessCochainStalk i a V hV
  let r := relativeSingularCohomologyMap C (chartPairInclusion a V) (chartPairInclusion_mapsTo a V) 6
  have hglobal : ambientPoleToRelativeBetti w = witnessIntegratedDoublePoleClass u :=
    (witnessGlobalDoublePoleClass_of_hypercohomology w).symm.trans (witnessGlobalDoublePoleClass_eq_integration u)
  change g (ambientPoleToRelativeBetti w) = c (chartHolomorphicTopClass a V (witnessDoublePoleChartForm a V u))
  calc
    _ = g (witnessIntegratedDoublePoleClass u) := congrArg (fun x : WitnessRelativeBetti6 => g x) hglobal
    _ = c (r (witnessIntegratedDoublePoleClass u)) :=
      (ConcreteCategory.congr_hom (chartRelativeClassToWitnessCochainStalk_comp i a V hV)
        (witnessIntegratedDoublePoleClass u)).symm
    _ = _ := congrArg (fun x : relativeSingularCohomology C (TopCat.of V) (chartRemoved a V) 6 => c x)
      (witnessIntegratedDoublePoleClass_chartRestriction a V u)

/-- Local exactness on the affine chart suffices to kill the integrated
global pole in the actual ordinary ambient point stalk. -/
theorem witnessPoleCochainGerm_eq_zero_of_chartSimplePoleDifferential (i : Fin 2) (a : AmbientChartIndex)
    (V : Opens AmbientModel) (hV : point i ∈ chartAmbientImage a V)
    (w : WitnessPoleHypercohomology5) (η : Holomorphic.DeRhamComplex.forms AmbientModel V 4)
    (hη : witnessDoublePoleChartForm a V (witnessPoleHypercohomologyForm w) =
      affinePoleOnOpen a 5 2 V (affinePoleDifferentialNumeratorOnOpen a 4 V η)) :
    compactRelativeComplexPointCochainGerm i 6 (chartAmbientImage a V) hV
      (ambientPoleToRelativeBetti w) = 0 := by
  rw [witnessPoleCochainGerm_eq_chart, hη]
  exact chartDoublePoleDifferential_witnessGerm_eq_zero i a V hV η

private theorem chartImage_mem_of_model_mem (i : Fin 2) (a : AmbientChartIndex) (x : AmbientModel)
    (hx : point i = ambientChartParametrization a x) (V : Opens AmbientModel) (hV : x ∈ V) :
    point i ∈ chartAmbientImage a V := ⟨x, hV, hx.symm⟩

private theorem chartRelativeClassToWitnessCochainStalk_res (i : Fin 2) (a : AmbientChartIndex)
    {V W : Opens AmbientModel} (h : V ⟶ W) (hV : point i ∈ chartAmbientImage a V) :
    (chartRelativeP a).map h.op ≫ chartRelativeClassToWitnessCochainStalk i a V hV =
      chartRelativeClassToWitnessCochainStalk i a W
        (Set.image_mono (leOfHom h) hV) := by
  let V' := chartAmbientImage a V
  let W' := chartAmbientImage a W
  let j : V' ⟶ W' := homOfLE (Set.image_mono (leOfHom h))
  let k := (Opens.toTopCat ambientTop).map j
  let f := (Opens.toTopCat (TopCat.of AmbientModel)).map h
  let eV := (chartImageIso a V).inv
  let eW := (chartImageIso a W).inv
  let hf : MapsTo f (chartRemoved a V) (chartRemoved a W) := fun _ hx => hx
  let hk : MapsTo k (relativeOpenSubspace A V') (relativeOpenSubspace A W') := fun _ hx => hx
  let hW : point i ∈ W' := j.le hV
  let G (U : Opens ambientTop) (hu : point i ∈ U) :=
    homologyMap (relativeSheafCochainGerm C ambientTop A U (point i) hu) 6
  let r := relativeSingularCohomologyMap C k hk 6
  have hcomm : eV ≫ f = k ≫ eW := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    apply (ambientChartParametrization_isOpenEmbedding a).injective
    let v := chartImageEquiv a V
    let w := chartImageEquiv a W
    change (v (v.symm y)).val = (w (w.symm (k y))).val
    rw [v.apply_symm_apply, w.apply_symm_apply]
    rfl
  have hcochain : r ≫ G V' hV = G W' hW := by
    change homologyMap ((relativeCochainPresheaf C ambientTop A).map j.op) 6 ≫ _ = _
    rw [← homologyMap_comp, relativeSheafCochainGerm_restrict]
  change relativeSingularCohomologyMap C f hf 6 ≫
      (relativeSingularCohomologyMap C eV (chartImage_inv_mapsTo a V) 6 ≫ G V' hV) =
    relativeSingularCohomologyMap C eW (chartImage_inv_mapsTo a W) 6 ≫ G W' hW
  rw [← Category.assoc, relativeSingularCohomologyMap_comp]
  rw [relativeMap_congr hcomm _ (fun _ hx => chartImage_inv_mapsTo a W (hk hx)) 6]
  rw [← relativeSingularCohomologyMap_comp C k eW hk (chartImage_inv_mapsTo a W), Category.assoc, hcochain]

set_option maxHeartbeats 2200000 in
private def chartRelativeCocone (i : Fin 2) (a : AmbientChartIndex) (x : TopCat.of AmbientModel)
    (hx : point i = ambientChartParametrization a x) :
    Cocone ((OpenNhds.inclusion x).op ⋙ chartRelativeP a) where
  pt := WitnessRelativeCochainPointStalk i
  ι := {
    app U := chartRelativeClassToWitnessCochainStalk i a U.unop.1
      (chartImage_mem_of_model_mem i a x hx U.unop.1 U.unop.2)
    naturality U V j := by
      let h : V.unop.1 ⟶ U.unop.1 := homOfLE (leOfHom j.unop)
      let hV := chartImage_mem_of_model_mem i a x hx V.unop.1 V.unop.2
      let hU := chartImage_mem_of_model_mem i a x hx U.unop.1 U.unop.2
      exact (chartRelativeClassToWitnessCochainStalk_res i a h hV).trans
        (Category.comp_id (chartRelativeClassToWitnessCochainStalk i a U.unop.1 hU)).symm }

/-- The ordinary local relative stalk of a chart maps canonically to the
genuine ambient cochain stalk. This map uses all neighborhoods of the point. -/
def chartRelativeStalkToWitnessCochainStalk (i : Fin 2) (a : AmbientChartIndex) (x : TopCat.of AmbientModel)
    (hx : point i = ambientChartParametrization a x) :
    (chartRelativeP a).stalk x ⟶ WitnessRelativeCochainPointStalk i :=
  colimit.desc _ (chartRelativeCocone i a x hx)

theorem chartRelativeStalkToWitnessCochainStalk_germ (i : Fin 2) (a : AmbientChartIndex) (x : TopCat.of AmbientModel)
    (hx : point i = ambientChartParametrization a x) (V : Opens AmbientModel) (hV : x ∈ V) :
    (chartRelativeP a).germ V x hV ≫ chartRelativeStalkToWitnessCochainStalk i a x hx =
      chartRelativeClassToWitnessCochainStalk i a V
        (chartImage_mem_of_model_mem i a x hx V hV) := by
  exact colimit.ι_desc (chartRelativeCocone i a x hx) (op ⟨V, hV⟩)

#print axioms chartRelativeClassToWitnessCochainStalk_comp
#print axioms chartDoublePoleDifferential_witnessGerm_eq_zero
#print axioms witnessPoleCochainGerm_eq_chart
#print axioms witnessPoleCochainGerm_eq_zero_of_chartSimplePoleDifferential
#print axioms chartRelativeStalkToWitnessCochainStalk_germ

end

end MumfordUpstream.CubicAmbientTopology
