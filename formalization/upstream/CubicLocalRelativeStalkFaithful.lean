import MumfordUpstream.CubicLocalPoleCochainGerm

/-! Ordinary relative cohomology computed in an analytic chart embeds
in the actual cohomology of the ambient relative cochain stalk. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Opposite Set TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeStalk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := TopCat.of AmbientModel
private abbrev A := (ambientComplement : Set ambientTop)
private abbrev point := compactWitnessAmbientSingularPoint
private abbrev P := relativeCohomologyPresheaf C ambientTop A 6
private abbrev chartA (a : AmbientChartIndex) := (affineComplement a : Set X)
private abbrev chartP (a : AmbientChartIndex) := relativeCohomologyPresheaf C X (chartA a) 6

private def openedChartEquiv (a : AmbientChartIndex) (V : Opens X) :
    ↥V ≃ₜ ↥(chartAmbientImage a V) :=
  (ambientChartParametrization_isOpenEmbedding a).isEmbedding.homeomorphImage (V : Set AmbientModel)

private def inverseOpenedChart (a : AmbientChartIndex) (V : Opens X) :
    TopCat.of (chartAmbientImage a V) ⟶ TopCat.of V :=
  (TopCat.isoOfHomeo (openedChartEquiv a V)).inv

private theorem inverseOpenedChart_mapsTo (a : AmbientChartIndex) (V : Opens X) :
    MapsTo (inverseOpenedChart a V) (relativeOpenSubspace A (chartAmbientImage a V))
      (relativeOpenSubspace (chartA a) V) := by
  let e := openedChartEquiv a V
  intro y hy
  change (e.symm y).val ∈ (affineComplement a : Set AmbientModel)
  rw [affineComplement_preimage, Set.mem_preimage]
  change (e (e.symm y)).val ∈ A
  rw [e.apply_symm_apply]
  exact hy

private theorem relativeMap_congr' {U V : TopCat.{0}} {f g : U ⟶ V} (h : f = g)
    {Z : Set U} {B : Set V} (hf : MapsTo f Z B) (hg : MapsTo g Z B) :
    relativeSingularCohomologyMap C f hf 6 = relativeSingularCohomologyMap C g hg 6 := by
  subst g
  rfl

private theorem chartCoefficients_restrict_zero (a : AmbientChartIndex) (V : Opens X)
    (x : X) (hx : x ∈ V) (p : ambientTop) (hp : p = ambientChartParametrization a x)
    (Q : Opens ambientTop) (hQ : p ∈ Q) (j : Q ⟶ chartAmbientImage a V)
    (v : (chartP a).obj (op V))
    (hz : P.map j.op (relativeSingularCohomologyMap C (inverseOpenedChart a V)
      (inverseOpenedChart_mapsTo a V) 6 v) = 0) :
    (chartP a).germ V x hx v = 0 := by
  let W := chartPreimageOpen a Q
  have hw : x ∈ W := by
    change ambientChartParametrization a x ∈ Q
    rw [← hp]
    exact hQ
  have hWV : W ≤ V := by
    intro y hy
    obtain ⟨z, hz, ez⟩ := (leOfHom j) hy
    exact ((ambientChartParametrization_isOpenEmbedding a).injective ez) ▸ hz
  let q : TopCat.of W ⟶ TopCat.of Q :=
    TopCat.ofHom ⟨fun y => ⟨ambientChartParametrization a y.val, y.property⟩,
      ((ambientChartParametrization_isOpenEmbedding a).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let k := (Opens.toTopCat ambientTop).map j
  let r := (Opens.toTopCat X).map (homOfLE hWV)
  let d := inverseOpenedChart a V
  have hq : MapsTo q (relativeOpenSubspace (chartA a) W) (relativeOpenSubspace A Q) := by
    intro y hy
    change ambientChartParametrization a y.val ∈ A
    change y.val ∈ (affineComplement a : Set AmbientModel) at hy
    rw [affineComplement_preimage, Set.mem_preimage] at hy
    exact hy
  let hk : MapsTo k (relativeOpenSubspace A Q) (relativeOpenSubspace A (chartAmbientImage a V)) := fun _ hy => hy
  let hr : MapsTo r (relativeOpenSubspace (chartA a) W) (relativeOpenSubspace (chartA a) V) := fun _ hy => hy
  let hd := inverseOpenedChart_mapsTo a V
  have hcomm : (q ≫ k) ≫ d = r := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    apply (ambientChartParametrization_isOpenEmbedding a).injective
    let e := openedChartEquiv a V
    change (e (e.symm (k (q y)))).val = ambientChartParametrization a y.val
    rw [e.apply_symm_apply]
    rfl
  have hnat : relativeSingularCohomologyMap C r hr 6 =
      (relativeSingularCohomologyMap C d hd 6 ≫ relativeSingularCohomologyMap C k hk 6) ≫
        relativeSingularCohomologyMap C q hq 6 := by
    rw [Category.assoc, relativeSingularCohomologyMap_comp, relativeSingularCohomologyMap_comp]
    exact relativeMap_congr' hcomm.symm _ _
  have hzero : (chartP a).map (homOfLE hWV).op v = 0 := by
    change relativeSingularCohomologyMap C r hr 6 v = 0
    rw [hnat]
    change relativeSingularCohomologyMap C q hq 6
      (P.map j.op (relativeSingularCohomologyMap C d hd 6 v)) = 0
    rw [hz, map_zero]
  rw [← (chartP a).germ_res_apply (homOfLE hWV) x hw v, hzero, map_zero]

/-- The ordinary cochain-stalk comparison is faithful on the relative
Betti stalk in the chart. The proof shrinks to an actual ambient
neighborhood on which the ambient germ is zero. -/
theorem chartRelativeStalkToWitnessCochainStalk_injective (i : Fin 2) (a : AmbientChartIndex)
    (x : X) (hx : point i = ambientChartParametrization a x) :
    Function.Injective (chartRelativeStalkToWitnessCochainStalk i a x hx) := by
  apply (injective_iff_map_eq_zero (chartRelativeStalkToWitnessCochainStalk i a x hx).hom).mpr
  intro w hw
  obtain ⟨V, hV, v, rfl⟩ := (chartP a).exists_germ_eq w
  let V' := chartAmbientImage a V
  have hV' : point i ∈ V' := ⟨x, hV, hx.symm⟩
  let u := relativeSingularCohomologyMap C (inverseOpenedChart a V) (inverseOpenedChart_mapsTo a V) 6 v
  have hgeom := ConcreteCategory.congr_hom (chartRelativeStalkToWitnessCochainStalk_germ i a x hx V hV) v
  change chartRelativeStalkToWitnessCochainStalk i a x hx ((chartP a).germ V x hV v) = _ at hgeom
  rw [hgeom] at hw
  change homologyMap (relativeSheafCochainGerm C ambientTop A V' (point i) hV') 6 u = 0 at hw
  have hg := ConcreteCategory.congr_hom (relativeSheafStalkCohomologyIso_germ C ambientTop A V' (point i) hV' 6) u
  change (relativeSheafStalkCohomologyIso C ambientTop A (point i) 6).hom
      (homologyMap (relativeSheafCochainGerm C ambientTop A V' (point i) hV') 6 u) =
      P.germ V' (point i) hV' u at hg
  rw [hw, map_zero] at hg
  have hg' : P.germ V' (point i) hV' u = P.germ V' (point i) hV' 0 := hg.symm.trans (map_zero _).symm
  obtain ⟨Q, hQ, j, k, hk⟩ := P.germ_eq (point i) hV' hV' u 0 hg'
  exact chartCoefficients_restrict_zero a V x hV (point i) hx Q hQ j v (hk.trans (map_zero _))

/-- Every ambient cochain stalk class can be represented in the
given analytic chart. -/
theorem chartRelativeStalkToWitnessCochainStalk_surjective (i : Fin 2) (a : AmbientChartIndex)
    (x : X) (hx : point i = ambientChartParametrization a x) :
    Function.Surjective (chartRelativeStalkToWitnessCochainStalk i a x hx) := by
  intro β
  let E := relativeSheafStalkCohomologyIso C ambientTop A (point i) 6
  obtain ⟨U, hU, u, hu⟩ := P.exists_germ_eq (E.hom β)
  let V := chartPreimageOpen a U
  have hV : x ∈ V := by
    change ambientChartParametrization a x ∈ U
    rw [← hx]
    exact hU
  let V' := chartAmbientImage a V
  have hV' : point i ∈ V' := ⟨x, hV, hx.symm⟩
  let j : V' ⟶ U := homOfLE (by
    rintro _ ⟨y, hy, rfl⟩
    exact hy)
  let e : TopCat.of V ≅ TopCat.of V' := TopCat.isoOfHomeo (openedChartEquiv a V)
  have he : MapsTo e.hom (relativeOpenSubspace (chartA a) V) (relativeOpenSubspace A V') := by
    intro y hy
    change ambientChartParametrization a y.val ∈ A
    change y.val ∈ (affineComplement a : Set AmbientModel) at hy
    rw [affineComplement_preimage, Set.mem_preimage] at hy
    exact hy
  let u' := P.map j.op u
  let v := relativeSingularCohomologyMap C e.hom he 6 u'
  let L := chartRelativeStalkToWitnessCochainStalk i a x hx
  refine ⟨(chartP a).germ V x hV v, (ConcreteCategory.bijective_of_isIso E.hom).injective ?_⟩
  have hgeom := ConcreteCategory.congr_hom (chartRelativeStalkToWitnessCochainStalk_germ i a x hx V hV) v
  change L ((chartP a).germ V x hV v) = _ at hgeom
  rw [hgeom]
  let d := inverseOpenedChart a V
  let hd := inverseOpenedChart_mapsTo a V
  have hpair : relativeSingularCohomologyMap C e.hom he 6 ≫ relativeSingularCohomologyMap C d hd 6 = 𝟙 _ := by
    rw [relativeSingularCohomologyMap_comp]
    have hcomm : d ≫ e.hom = 𝟙 (TopCat.of V') := e.inv_hom_id
    exact (relativeMap_congr' hcomm _ (fun _ y => y)).trans
      (relativeSingularCohomologyMap_id C (TopCat.of V') (relativeOpenSubspace A V') 6)
  have hpair' : relativeSingularCohomologyMap C d hd 6 v = u' :=
    ConcreteCategory.congr_hom hpair u'
  change E.hom (homologyMap (relativeSheafCochainGerm C ambientTop A V' (point i) hV') 6
    (relativeSingularCohomologyMap C d hd 6 v)) = E.hom β
  rw [hpair']
  have hg := ConcreteCategory.congr_hom (relativeSheafStalkCohomologyIso_germ C ambientTop A V' (point i) hV' 6) u'
  change E.hom (homologyMap (relativeSheafCochainGerm C ambientTop A V' (point i) hV') 6 u') =
    P.germ V' (point i) hV' u' at hg
  exact hg.trans ((P.germ_res_apply j (point i) hV' u).trans hu)

/-- The ordinary relative cohomology stalk in the analytic chart
canonically identifies with the ambient relative cochain stalk. -/
def chartRelativeStalkToWitnessCochainStalk_equiv (i : Fin 2) (a : AmbientChartIndex)
    (x : X) (hx : point i = ambientChartParametrization a x) :
    (chartP a).stalk x ≃ₗ[ℂ] WitnessRelativeCochainPointStalk i :=
  LinearEquiv.ofBijective (chartRelativeStalkToWitnessCochainStalk i a x hx).hom
    ⟨chartRelativeStalkToWitnessCochainStalk_injective i a x hx,
      chartRelativeStalkToWitnessCochainStalk_surjective i a x hx⟩

#print axioms chartRelativeStalkToWitnessCochainStalk_injective
#print axioms chartRelativeStalkToWitnessCochainStalk_equiv

end

end MumfordUpstream.CubicAmbientTopology
