import MumfordUpstream.CubicFamilyPointKernel
import MumfordUpstream.CubicDivisorLocalOrientation
import MumfordUpstream.RationalOrientationSheaf

/-! The complex normal orientation of the moving cubic is obtained by
pulling back the normal-line class by the actual chart equations. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Opposite Set TopologicalSpace MvPolynomial
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.DivisorOrientationOverlap
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.RationalOrientationSheaf
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates
open OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteComplexLocalPurity.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev punctured := ({0} : Set ℂ)ᶜ
private abbrev S (q : CubicPlaneParameter) := range (cubicFamilyClosedInclusion q)
private abbrev P (q : CubicPlaneParameter) (n : ℕ) := relativeCohomologyPresheaf Q ambientTop (S q)ᶜ n

def cubicFamilyEquationOnOpen (q : CubicPlaneParameter) (a : AmbientChartIndex) : TopCat.of (ambientChartOpen a) ⟶ TopCat.of ℂ :=
  TopCat.ofHom ⟨fun y => cubicAnalyticEquation (coefficients q.rows q.2) a (ambientAnalyticChart a y.val),
    (cubicAnalyticEquation_contDiff (coefficients q.rows q.2) a 0).continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (ambientAnalyticChart a).continuousOn)⟩

theorem cubicFamilyEquationOnOpen_mapsTo (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    MapsTo (cubicFamilyEquationOnOpen q a) (relativeOpenSubspace (S q)ᶜ (ambientChartOpen a)) punctured := by
  intro y hy hz
  apply hy
  change y.val ∈ range (cubicFamilyClosedInclusion q)
  rw [cubicFamilyClosedInclusion_range]
  have he := (cubicAnalyticLocus_chart (coefficients q.rows q.2) a (ambientAnalyticChart a y.val)).mpr hz
  rw [← ambientAnalyticChart_symm_apply, (ambientAnalyticChart a).left_inv y.property] at he
  exact he

def cubicFamilyLocalNormalClass (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    (P q 2).obj (op (ambientChartOpen a)) :=
  @divisorEquationClass ambientTop (S q) (ambientChartOpen a) 2
    (cubicFamilyEquationOnOpen q a) (cubicFamilyEquationOnOpen_mapsTo q a) normalLineOrientation

theorem cubicFamilyNormalClass_germ_eq (q : CubicPlaneParameter) (a b : AmbientChartIndex) (x : ambientTop)
    (ha : x ∈ ambientChartOpen a) (hb : x ∈ ambientChartOpen b) :
    (P q 2).germ (ambientChartOpen a) x ha (cubicFamilyLocalNormalClass q a) =
      (P q 2).germ (ambientChartOpen b) x hb (cubicFamilyLocalNormalClass q b) := by
  let W := ambientChartOpen a ⊓ ambientChartOpen b
  let g := overlapFactor a b
  have hx : x ∈ W := ⟨ha,hb⟩
  have hm (y : W) : cubicFamilyEquationOnOpen q b ⟨y.val,y.property.2⟩ =
      g y * cubicFamilyEquationOnOpen q a ⟨y.val,y.property.1⟩ := by
    let A := coefficients q.rows q.2
    change cubicAnalyticEquation A b (ambientAnalyticChart b y.val) =
      ambientDefiningFactor a b (ambientAnalyticChart a y.val) * cubicAnalyticEquation A a (ambientAnalyticChart a y.val)
    have h := cubicAnalyticEquation_overlap A a b (ambientAnalyticChart a y.val) (chartImage_mem_overlap a b y.property)
    change cubicAnalyticEquation A b (ambientAnalyticChart b ((ambientAnalyticChart a).symm (ambientAnalyticChart a y.val))) = _ at h
    rwa [(ambientAnalyticChart a).left_inv y.property.1] at h
  have hg : g ⟨x,hx⟩ ≠ 0 := ambientDefiningFactor_ne_zero a b (ambientAnalyticChart a x) (chartImage_mem_overlap a b hx)
  exact @divisorEquationGerm_eq_of_overlap ambientTop (S q) (ambientChartOpen a) (ambientChartOpen b) W
    inf_le_left inf_le_right 2 x hx (cubicFamilyEquationOnOpen q a) (cubicFamilyEquationOnOpen q b) g
    (cubicFamilyEquationOnOpen_mapsTo q a) (cubicFamilyEquationOnOpen_mapsTo q b) hm hg normalLineOrientation

def cubicFamilyRelativeSheaf (q : CubicPlaneParameter) (n : ℕ) : ambientTop.Sheaf (ModuleCat.{0} ℚ) :=
  (presheafToSheaf (Opens.grothendieckTopology ambientTop) (ModuleCat.{0} ℚ)).obj (P q n)

def cubicFamilyRelativeSheafUnit (q : CubicPlaneParameter) (n : ℕ) : (P q n) ⟶ (cubicFamilyRelativeSheaf q n).presheaf :=
  toSheafify (Opens.grothendieckTopology ambientTop) (P q n)

/-- The equation classes glue to a unique section of the actual rational
relative support sheaf. -/
theorem existsUnique_cubicFamilyGlobalOrientation (q : CubicPlaneParameter) :
    ∃! s : (cubicFamilyRelativeSheaf q 2).presheaf.obj (op ⊤), ∀ a : AmbientChartIndex,
      (cubicFamilyRelativeSheaf q 2).presheaf.map (homOfLE (le_top : ambientChartOpen a ≤ ⊤)).op s =
        (cubicFamilyRelativeSheafUnit q 2).app _ (cubicFamilyLocalNormalClass q a) := by
  let F := cubicFamilyRelativeSheaf q 2
  let u := cubicFamilyRelativeSheafUnit q 2
  let L := cubicFamilyLocalNormalClass q
  refine F.existsUnique_gluing' ambientChartOpen ⊤ (fun _ => homOfLE le_top) ?_
    (fun a => u.app _ (L a)) ?_
  · intro x _
    rw [Opens.mem_iSup]
    exact ambientAnalyticCharts_cover x
  · intro a b
    apply TopCat.Presheaf.section_ext F
    intro x hx
    rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply]
    let f := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map u
    have ha := TopCat.Presheaf.stalkFunctor_map_germ_apply (ambientChartOpen a) x hx.1 u (L a)
    have hb := TopCat.Presheaf.stalkFunctor_map_germ_apply (ambientChartOpen b) x hx.2 u (L b)
    exact ha.symm.trans ((congrArg (fun v => f v) (cubicFamilyNormalClass_germ_eq q a b x hx.1 hx.2)).trans hb)

def cubicFamilyGlobalOrientation (q : CubicPlaneParameter) : (cubicFamilyRelativeSheaf q 2).presheaf.obj (op ⊤) :=
  Classical.choose (existsUnique_cubicFamilyGlobalOrientation q)

theorem cubicFamilyGlobalOrientation_restrict (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    (cubicFamilyRelativeSheaf q 2).presheaf.map (homOfLE (le_top : ambientChartOpen a ≤ ⊤)).op (cubicFamilyGlobalOrientation q) =
      (cubicFamilyRelativeSheafUnit q 2).app _ (cubicFamilyLocalNormalClass q a) :=
  (Classical.choose_spec (existsUnique_cubicFamilyGlobalOrientation q)).1 a

private theorem familyEquation_matches_normalCoordinate (q : CubicPlaneParameter) (a : CubicFamilyFibre q)
    (hJ : a.val ∉ cubicProjectiveJacobianLocus (coefficients q.rows q.2)) :
    ∃ (c : AmbientChartIndex) (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (N : ImmersionNormalPair E ℂ (cubicFamilyClosedInclusion q) a) (h : N.openNeighborhood ≤ ambientChartOpen c),
      ((Opens.toTopCat ambientTop).map (homOfLE h)) ≫ cubicFamilyEquationOnOpen q c = N.normalCoordinate := by
  obtain ⟨b,p,i,N,hN⟩ := cubicFamilyEquationNormalPair q a hJ
  let c : AmbientChartIndex := (b,p)
  have h : N.openNeighborhood ≤ ambientChartOpen c := by
    intro y hy
    obtain ⟨z,hz,_⟩ := hN y hy
    change y ∈ (ambientAnalyticChart c).source
    rw [ambientAnalyticChart_source]
    exact ⟨(modelToPatch p).symm z, by simpa only [ambientChartParametrization,c,ContinuousLinearEquiv.apply_symm_apply] using hz⟩
  refine ⟨c,_,inferInstance,inferInstance,N,h,?_⟩
  ext y
  obtain ⟨z,hz,hz'⟩ := hN y.val y.property
  have hA : (ambientAnalyticChart c).symm ((modelToPatch p).symm z) = y.val := by
    rw [ambientAnalyticChart_symm_apply]
    simpa only [ambientChartParametrization,c,ContinuousLinearEquiv.apply_symm_apply] using hz
  have hT : (modelToPatch p).symm z ∈ (ambientAnalyticChart c).target := by
    rw [ambientAnalyticChart_target]
    exact mem_univ _
  have hVz : ambientAnalyticChart c y.val = (modelToPatch p).symm z :=
    (congrArg (ambientAnalyticChart c) hA).symm.trans ((ambientAnalyticChart c).right_inv hT)
  change cubicAnalyticEquation (coefficients q.rows q.2) c (ambientAnalyticChart c y.val) = (N.ambientChart y.val).2
  rw [hVz]
  simpa only [cubicAnalyticEquation,c,ContinuousLinearEquiv.apply_symm_apply] using hz'.symm

def cubicFamilyRelativeSheafStalkIso (q : CubicPlaneParameter) (n : ℕ) (x : ambientTop) :
    (cubicFamilyRelativeSheaf q n).presheaf.stalk x ≅ (P q n).stalk x := by
  let f := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) x).map (cubicFamilyRelativeSheafUnit q n)
  let hf : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := ambientTop) x (ModuleCat.{0} ℚ) (P q n)
  exact (@asIso _ _ _ _ f hf).symm

theorem cubicFamilyGlobalOrientation_germ_ne_zero (q : CubicPlaneParameter) (a : CubicFamilyFibre q)
    (hJ : a.val ∉ cubicProjectiveJacobianLocus (coefficients q.rows q.2)) :
    (cubicFamilyRelativeSheaf q 2).presheaf.germ ⊤ a.val (by trivial) (cubicFamilyGlobalOrientation q) ≠ 0 := by
  obtain ⟨c,E,_,_,N,h,he⟩ := familyEquation_matches_normalCoordinate q a hJ
  let y := a.val
  let hy : y ∈ ambientChartOpen c := h N.point_mem_neighborhood
  let F := cubicFamilyRelativeSheaf q 2
  let u := cubicFamilyRelativeSheafUnit q 2
  let f := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) y).map u
  let : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := ambientTop) y (ModuleCat.{0} ℚ) (P q 2)
  have hNormal : (P q 2).germ (ambientChartOpen c) y hy (cubicFamilyLocalNormalClass q c) =
      (N.normalStalkCohomologyIso 2).hom normalLineOrientation :=
    divisorClassGerm_eq_normalStalk N h 2 (cubicFamilyEquationOnOpen q c) (cubicFamilyEquationOnOpen_mapsTo q c) he normalLineOrientation
  rw [← F.presheaf.germ_res_apply (homOfLE (le_top : ambientChartOpen c ≤ ⊤)) y hy, cubicFamilyGlobalOrientation_restrict]
  intro h0
  have h0' := TopCat.Presheaf.stalkFunctor_map_germ_apply (ambientChartOpen c) y hy u (cubicFamilyLocalNormalClass q c)
  have hz : (P q 2).germ (ambientChartOpen c) y hy (cubicFamilyLocalNormalClass q c) = 0 :=
    (asIso f).toLinearEquiv.injective ((h0'.trans h0).trans f.hom.map_zero.symm)
  rw [hNormal] at hz
  exact normalLineOrientation_ne_zero ((N.normalStalkCohomologyIso 2).toLinearEquiv.injective (by simpa using hz))

def cubicFamilyOrientationMap (q : CubicPlaneParameter) : constantRationalSheaf ambientTop ⟶ cubicFamilyRelativeSheaf q 2 :=
  sectionConstantMap (cubicFamilyRelativeSheaf q 2) (cubicFamilyGlobalOrientation q)

/-- The complex orientation class generates the degree-two rational
support line at every regular point of the moving cubic. -/
theorem cubicFamilyOrientationMap_stalk_isIso (q : CubicPlaneParameter) (a : CubicFamilyFibre q)
    (hJ : a.val ∉ cubicProjectiveJacobianLocus (coefficients q.rows q.2)) :
    IsIso ((rationalStalkFunctor a.val).map (cubicFamilyOrientationMap q)) :=
  sectionConstantMap_stalk_isIso (cubicFamilyRelativeSheaf q 2) (cubicFamilyGlobalOrientation q) a.val
    (cubicFamilyRelativeSheafStalkIso q 2 a.val ≪≫ cubicFamilyRelativeCohomologyStalk_twoIso q a hJ)
    (cubicFamilyGlobalOrientation_germ_ne_zero q a hJ)

#print axioms existsUnique_cubicFamilyGlobalOrientation
#print axioms cubicFamilyOrientationMap_stalk_isIso

end

end MumfordUpstream.CubicAmbientTopology
