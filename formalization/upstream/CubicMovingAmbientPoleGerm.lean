import MumfordUpstream.CubicMovingOddPoleKernel
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeStalk

/-! The ambient ordinary Betti relative germs of a moving pole agree
with its actual finite-chart relative periods. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory HomologicalComplex Opposite Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev A (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev U (q : CubicPlaneParameter) := movingCubicComplement q
private abbrev O (q : CubicPlaneParameter) := (⊤ : Opens ambientTop) ⊓ U q
private abbrev T (q : CubicPlaneParameter) := divisorChartComplement (A q) finiteEChart
private abbrev R (q : CubicPlaneParameter) (W : Opens AmbientModel) :=
  relativeOpenSubspace (T q : Set (TopCat.of AmbientModel)) W
private abbrev P (q : CubicPlaneParameter) := relativeCohomologyPresheaf C ambientTop (U q : Set ambientTop) 6
private abbrev point (q : CubicPlaneParameter) := movingSectionAmbientPoint q.rows q.2

def movingFullComplementEquiv (q : CubicPlaneParameter) : U q ≃ₜ O q where
  toFun x := ⟨x.val,trivial,x.property⟩
  invFun x := ⟨x.val,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private abbrev K (q : CubicPlaneParameter) :=
  Holomorphic.DeRhamComplex.complex AmbientModel (O q)

def movingAmbientTopCocycle (q : CubicPlaneParameter) (form : (K q).X 5) :
    Representatives.cochainCocycles (K q) 5 :=
  ⟨form,(Representatives.mem_cochainCocycles_iff (K q) 5 _).mpr (by
    rw [Holomorphic.DeRhamComplex.complex_d AmbientModel (O q) 5]
    apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
    change Module.finrank ℂ AmbientModel < 6
    simp [AmbientModel])⟩

/-- Ambient degree-six relative Betti class of a moving complement
top form, using ordinary integration and the connecting map. -/
def movingAmbientHolomorphicTopClass (q : CubicPlaneParameter) (form : (K q).X 5) :
    relativeSingularCohomology C ambientTop (U q : Set ambientTop) 6 :=
  relativeCohomologyConnecting C ambientTop (U q : Set ambientTop) 5
    (Functor.singularCohomologyPullback C (TopCat.isoOfHomeo (movingFullComplementEquiv q)).hom 5
      (holomorphicChartCohomologyToBetti (O q) 5
        (Representatives.cochainClass (K q) 5 (movingAmbientTopCocycle q form))))

private theorem movingChartPairInclusion_mapsTo (q : CubicPlaneParameter) (W : Opens AmbientModel) :
    MapsTo (chartPairInclusion finiteEChart W) (R q W) (U q : Set ambientTop) :=
  fun x hx => ((A q).equationComplement finiteEChart x.val).mp hx

private def movingChartToAmbientComplement (q : CubicPlaneParameter) (W : Opens AmbientModel) :
    ↥(W ⊓ T q) → O q := fun x =>
  ⟨ambientChartParametrization finiteEChart x.val,trivial,
    ((A q).equationComplement finiteEChart x.val).mp x.property.2⟩

private theorem movingChartToAmbientComplement_holomorphic (q : CubicPlaneParameter) (W : Opens AmbientModel) :
    ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ (movingChartToAmbientComplement q W) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ambientChartParametrization_contMDiff finiteEChart).comp contMDiff_subtype_val

/-- The degree-six ordinary relative class restricts to the integrated
class of the literal affine chart form. -/
theorem movingAmbientHolomorphicTopClass_restrict_chart
    (q : CubicPlaneParameter) (W : Opens AmbientModel) (form : (K q).X 5) :
    relativeSingularCohomologyMap C (chartPairInclusion finiteEChart W) (movingChartPairInclusion_mapsTo q W) 6
      (movingAmbientHolomorphicTopClass q form) =
    movingChartHolomorphicTopClass q W (movingFinitePoleChartForm q form W) := by
  let g := movingChartToAmbientComplement q W
  let hg := movingChartToAmbientComplement_holomorphic q W
  let f : TopCat.of ↥(W ⊓ T q) ⟶ TopCat.of ↥(O q) := TopCat.ofHom ⟨g,hg.continuous⟩
  let eU : TopCat.of (↥(U q)) ⟶ TopCat.of (↥(O q)) := (TopCat.isoOfHomeo (movingFullComplementEquiv q)).hom
  let eW : TopCat.of ↥(R q W) ⟶ TopCat.of ↥(W ⊓ T q) :=
    (TopCat.isoOfHomeo (movingChartComplementPairHomeomorphism q W)).inv
  let k := chartPairInclusion finiteEChart W
  let hk := movingChartPairInclusion_mapsTo q W
  let ks := OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap k hk
  let pf := Holomorphic.HolomorphicPullback.pullbackCochainMap g hg
  let wTop := movingAmbientTopCocycle q form
  let wClass := Representatives.cochainClass (K q) 5 wTop
  let b := holomorphicChartCohomologyToBetti (O q) 5 wClass
  let bW := holomorphicChartCohomologyToBetti (↥(W ⊓ T q)) 5
    (Representatives.cochainClass _ 5 (movingChartTopCocycle (W ⊓ T q) (movingFinitePoleChartForm q form W)))
  have hPole : RepresentativesNaturality.cochainCocycleMap pf 5 wTop =
      movingChartTopCocycle (W ⊓ T q) (movingFinitePoleChartForm q form W) := Subtype.ext rfl
  have hB := ConcreteCategory.congr_hom (holomorphicChartCohomologyToBetti_natural g hg 5) wClass
  change (homologyMap pf 5 ≫ _) wClass = (_ ≫ Functor.singularCohomologyPullback C f 5) wClass at hB
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,RepresentativesNaturality.cochainClass_naturality,hPole] at hB
  change bW = Functor.singularCohomologyPullback C f 5 b at hB
  have hPair : ks ≫ eU = eW ≫ f := by
    apply TopCat.ext
    intro x
    rfl
  have hC : Functor.singularCohomologyPullback C eU 5 ≫ Functor.singularCohomologyPullback C ks 5 =
      Functor.singularCohomologyPullback C f 5 ≫ Functor.singularCohomologyPullback C eW 5 := by
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp,hPair]
  let δU := relativeCohomologyConnecting C ambientTop (U q : Set ambientTop) 5
  let δW := relativeCohomologyConnecting C (TopCat.of W) (R q W) 5
  have hn := ConcreteCategory.congr_hom (relativeCohomologyConnecting_naturality C k hk 5)
    (Functor.singularCohomologyPullback C eU 5 b)
  change (δU ≫ _) _ = (Functor.singularCohomologyPullback C ks 5 ≫ δW) _ at hn
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at hn
  have he := ConcreteCategory.congr_hom hC b
  simp only [ConcreteCategory.comp_apply] at he
  change relativeSingularCohomologyMap C k hk 6 (δU (Functor.singularCohomologyPullback C eU 5 b)) =
    δW (Functor.singularCohomologyPullback C eW 5 bW)
  exact hn.trans ((congrArg (fun z => δW z) he).trans
    (congrArg (fun z => δW (Functor.singularCohomologyPullback C eW 5 z)) hB.symm))

/-- Ordinary relative Betti germ at the actual ambient marked point. -/
def movingAmbientRelativePointGerm (q : CubicPlaneParameter) (j : Fin 2) :
    relativeSingularCohomology C ambientTop (U q : Set ambientTop) 6 ⟶ (P q).stalk (point q j) :=
  (relativeCohomologyPresheafTopIso C ambientTop (U q : Set ambientTop) 6).inv ≫
    (P q).germ ⊤ (point q j) (by trivial)

private theorem movingRelativeTopIso_inv_restrict (q : CubicPlaneParameter) (W : Opens ambientTop) :
    (relativeCohomologyPresheafTopIso C ambientTop (U q : Set ambientTop) 6).inv ≫
      (P q).map (homOfLE (le_top : W ≤ ⊤)).op =
      relativeSingularCohomologyMap C W.inclusion' (fun _ hx => hx) 6 := by
  let g := (Opens.inclusionTopIso ambientTop).hom
  let f := (Opens.toTopCat ambientTop).map (homOfLE (le_top : W ≤ ⊤))
  change relativeSingularCohomologyMap C g (fun _ hx => hx) 6 ≫ relativeSingularCohomologyMap C f (fun _ hx => hx) 6 = _
  rw [relativeSingularCohomologyMap_comp]
  have he : f ≫ g = W.inclusion' := by apply TopCat.ext; intro x; rfl
  generalize_proofs a b
  cases he
  rfl

/-- Vanishing of the ordinary germ yields vanishing on a literal
open of the common finite chart containing that marked point. -/
theorem exists_moving_finite_chart_zero_of_germ_zero
    (q : CubicPlaneParameter) (j : Fin 2) (form : (K q).X 5)
    (h : movingAmbientRelativePointGerm q j (movingAmbientHolomorphicTopClass q form) = 0) :
    ∃ W : Opens AmbientModel, witnessAffineToAmbientModel (actualFramedCenter q.rows q.2 j) ∈ W ∧
      movingChartHolomorphicTopClass q W (movingFinitePoleChartForm q form W) = 0 := by
  let z := movingAmbientHolomorphicTopClass q form
  let s := point q j
  let y := (relativeCohomologyPresheafTopIso C ambientTop (U q : Set ambientTop) 6).inv z
  have hg : (P q).germ ⊤ s (by trivial) y = (P q).germ ⊤ s (by trivial) 0 := h.trans (map_zero _).symm
  obtain ⟨W,hW,i,i',hEq⟩ := (P q).germ_eq s (by trivial) (by trivial) y 0 hg
  have hZero : (P q).map i.op y = 0 := hEq.trans (map_zero _)
  have hi : i = homOfLE (le_top : W ≤ ⊤) := Subsingleton.elim _ _
  rw [hi] at hZero
  have hRes := ConcreteCategory.congr_hom (movingRelativeTopIso_inv_restrict q W) z
  change (P q).map (homOfLE (le_top : W ≤ ⊤)).op y = relativeSingularCohomologyMap C W.inclusion' (fun _ hx => hx) 6 z at hRes
  have hW0 := hRes.symm.trans hZero
  let V := chartPreimageOpen finiteEChart W
  have hs : witnessAffineToAmbientModel (actualFramedCenter q.rows q.2 j) ∈ V := by
    change ambientChartParametrization finiteEChart (witnessAffineToAmbientModel (actualFramedCenter q.rows q.2 j)) ∈ W
    simpa [s,point,movingSectionAmbientPoint,movingSectionChart] using hW
  let k : TopCat.of V ⟶ TopCat.of W := TopCat.ofHom ⟨fun x => ⟨ambientChartParametrization finiteEChart x.val,x.property⟩,
    ((ambientChartParametrization_isOpenEmbedding finiteEChart).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (R q V) (relativeOpenSubspace (U q : Set ambientTop) W) :=
    fun x hx => movingChartPairInclusion_mapsTo q V hx
  have hcomp : k ≫ W.inclusion' = chartPairInclusion finiteEChart V := by apply TopCat.ext; intro x; rfl
  refine ⟨V,hs,?_⟩
  rw [← movingAmbientHolomorphicTopClass_restrict_chart]
  have hm : relativeSingularCohomologyMap C (chartPairInclusion finiteEChart V)
      (movingChartPairInclusion_mapsTo q V) 6 =
      relativeSingularCohomologyMap C W.inclusion' (fun _ hx => hx) 6 ≫ relativeSingularCohomologyMap C k hk 6 := by
    rw [relativeSingularCohomologyMap_comp]
    generalize_proofs p p'
    cases hcomp
    rfl
  rw [hm,ConcreteCategory.comp_apply]
  change relativeSingularCohomologyMap C k hk 6 (relativeSingularCohomologyMap C W.inclusion' (fun _ hx => hx) 6 z) = 0
  exact (congrArg (fun b => relativeSingularCohomologyMap C k hk 6 b) hW0).trans (map_zero _)

/-- The actual ambient ordinary relative germs detect odd moving
double-pole sections, without a filtration or point-module hypothesis. -/
theorem movingOddDoublePole_eq_zero_of_ordinary_germs_zero
    (c : CertifiedCubicPlaneParameter) (form : (K c.val).X 5)
    (h : PoleTest (A c.val) 5 2 (movingMarks c.val) ⊤ form)
    (hOdd : movingGlobalComplementSign c.val 5 form = -form)
    (hg : ∀ j, movingAmbientRelativePointGerm c.val j (movingAmbientHolomorphicTopClass c.val form) = 0) :
    form = 0 :=
  movingOddDoublePole_eq_zero_of_local_relative_zero c form h hOdd
    (fun j => exists_moving_finite_chart_zero_of_germ_zero c.val j form (hg j))

#print axioms movingAmbientHolomorphicTopClass_restrict_chart
#print axioms exists_moving_finite_chart_zero_of_germ_zero
#print axioms movingOddDoublePole_eq_zero_of_ordinary_germs_zero

end
end MumfordUpstream.CubicAmbientTopology
