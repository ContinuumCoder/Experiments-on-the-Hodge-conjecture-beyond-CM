import MumfordUpstream.CubicLocalPoleIntegration

/-! Relative singular integration of the genuine sheaf of local pole forms. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Opposite TopologicalSpace HomologicalComplex Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open scoped ContDiff Manifold

noncomputable section

set_option synthInstance.maxHeartbeats 160000

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev X := TopCat.of AmbientModel
private abbrev A (a : AmbientChartIndex) := (affineComplement a : Set X)
private abbrev P (a : AmbientChartIndex) := relativeCohomologyPresheaf C X (A a) 6
private abbrev N : X.Presheaf (ModuleCat.{0} ℂ) := modelHolomorphicFormsPresheaf 5
private abbrev O (a : AmbientChartIndex) (V : Opens X) := ↥(V ⊓ affineComplement a)
private abbrev S (a : AmbientChartIndex) (V : Opens X) := relativeOpenSubspace (A a) V
private abbrev K (a : AmbientChartIndex) (V : Opens X) :=
  Holomorphic.DeRhamComplex.complex AmbientModel (O a V)

private theorem localHolomorphicCohomologyToRelative_restrict
    (a : AmbientChartIndex) {V W : Opens X} (h : V ≤ W) :
    homologyMap (Holomorphic.HolomorphicPullback.pullbackCochainMap
      (Opens.inclusion (inf_le_inf_right (affineComplement a) h))
      (contMDiff_inclusion (inf_le_inf_right (affineComplement a) h))) 5 ≫
        chartHolomorphicCohomologyToRelativeBetti a V =
      chartHolomorphicCohomologyToRelativeBetti a W ≫ (P a).map (homOfLE h).op := by
  let f : O a V → O a W := Opens.inclusion (inf_le_inf_right (affineComplement a) h)
  let hf : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ f := contMDiff_inclusion _
  let F : TopCat.of (O a V) ⟶ TopCat.of (O a W) := TopCat.ofHom ⟨f, hf.continuous⟩
  let g : TopCat.of V ⟶ TopCat.of W := (Opens.toTopCat X).map (homOfLE h)
  let hg : MapsTo g (S a V) (S a W) := fun _ hx => hx
  let k := OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap g hg
  let e (Z : Opens X) : TopCat.of (S a Z) ⟶ TopCat.of (O a Z) :=
    (TopCat.isoOfHomeo (chartComplementPairHomeomorphism a Z)).inv
  let δ (Z : Opens X) := relativeCohomologyConnecting C (TopCat.of Z) (S a Z) 5
  let q (Z : Opens X) := holomorphicChartCohomologyToBetti (O a Z) 5
  let hmap := homologyMap (Holomorphic.HolomorphicPullback.pullbackCochainMap f hf) 5
  have hcomp : e V ≫ F = k ≫ e W := by
    apply TopCat.ext
    intro x
    rfl
  have hp : Functor.singularCohomologyPullback C F 5 ≫ Functor.singularCohomologyPullback C (e V) 5 =
      Functor.singularCohomologyPullback C (e W) 5 ≫ Functor.singularCohomologyPullback C k 5 := by
    rw [← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp, hcomp]
  change hmap ≫ (q V ≫ Functor.singularCohomologyPullback C (e V) 5 ≫ δ V) =
    (q W ≫ Functor.singularCohomologyPullback C (e W) 5 ≫ δ W) ≫
      relativeSingularCohomologyMap C g hg 6
  have hn : hmap ≫ q V = q W ≫ Functor.singularCohomologyPullback C F 5 :=
    holomorphicChartCohomologyToBetti_natural f hf 5
  have hδ : δ W ≫ relativeSingularCohomologyMap C g hg 6 =
    Functor.singularCohomologyPullback C k 5 ≫ δ V :=
    relativeCohomologyConnecting_naturality C g hg 5
  simp only [Category.assoc, hδ, reassoc_of% hn, reassoc_of% hp]

theorem chartHolomorphicTopClass_restrict (a : AmbientChartIndex) {V W : Opens X} (h : V ≤ W)
    (η : (K a W).X 5) :
    (P a).map (homOfLE h).op (chartHolomorphicTopClass a W η) =
      chartHolomorphicTopClass a V (holomorphicOpenRestriction (inf_le_inf_right (affineComplement a) h) 5 η) := by
  have hmap := ConcreteCategory.congr_hom (localHolomorphicCohomologyToRelative_restrict a h)
    (Representatives.cochainClass (K a W) 5 (chartTopCocycle a W η))
  rw [ConcreteCategory.comp_apply, RepresentativesNaturality.cochainClass_naturality] at hmap
  exact hmap.symm

def chartHolomorphicTopClassLinear (a : AmbientChartIndex) (V : Opens X) :
    (K a V).X 5 →ₗ[ℂ] (P a).obj (op V) where
  toFun := chartHolomorphicTopClass a V
  map_add' η ξ := by
    unfold chartHolomorphicTopClass
    have h : chartTopCocycle a V (η + ξ) = chartTopCocycle a V η + chartTopCocycle a V ξ := rfl
    rw [h, map_add, map_add]
  map_smul' c η := by
    unfold chartHolomorphicTopClass
    have h : chartTopCocycle a V (c • η) = c • chartTopCocycle a V η := rfl
    rw [h, map_smul, map_smul]
    rfl

/-- Integrating actual chart poles is compatible with restriction and hence
is defined on germs. The input is the holomorphic top-form numerator. -/
def chartPoleNumeratorRelativeMap (a : AmbientChartIndex) (k : ℕ) :
    N ⟶ P a where
  app U := ModuleCat.ofHom ((chartHolomorphicTopClassLinear a U.unop).comp (affinePoleOnOpen a 5 k U.unop))
  naturality U V h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    let h' := leOfHom h.unop
    let ξ : Holomorphic.DeRhamComplex.forms AmbientModel U.unop 5 := η
    let r : U ⟶ V := (homOfLE h').op
    have hr : r = h := Subsingleton.elim _ _
    change chartHolomorphicTopClass a V.unop
      (affinePoleOnOpen a 5 k V.unop (holomorphicOpenRestriction h' 5 ξ)) =
      (P a).map h (chartHolomorphicTopClass a U.unop (affinePoleOnOpen a 5 k U.unop ξ))
    calc
      _ = chartHolomorphicTopClass a V.unop (holomorphicOpenRestriction
        (inf_le_inf_right (affineComplement a) h') 5 (affinePoleOnOpen a 5 k U.unop ξ)) :=
          congrArg (chartHolomorphicTopClass a V.unop) (affinePoleOnOpen_natural a 5 k h' ξ).symm
      _ = (P a).map r (chartHolomorphicTopClass a U.unop (affinePoleOnOpen a 5 k U.unop ξ)) :=
        (chartHolomorphicTopClass_restrict a h' (affinePoleOnOpen a 5 k U.unop ξ)).symm
      _ = _ := congrArg (fun g : U ⟶ V => (P a).map g
        (chartHolomorphicTopClass a U.unop (affinePoleOnOpen a 5 k U.unop ξ))) hr

/-- The ordinary relative Betti realization on all numerator germs in
the actual cubic chart. -/
def chartPoleNumeratorRelativeGerm (a : AmbientChartIndex) (k : ℕ) (x : X) :
    TopCat.Presheaf.stalk N x ⟶
      TopCat.Presheaf.stalk (P a) x :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).map (chartPoleNumeratorRelativeMap a k)

/-- On a germ represented on a neighborhood, the realization is the germ
of its actual relative class. -/
theorem chartPoleNumeratorRelativeGerm_germ (a : AmbientChartIndex) (k : ℕ) {x : X}
    (V : Opens X) (hx : x ∈ V) (η : Holomorphic.DeRhamComplex.forms AmbientModel V 5) :
    chartPoleNumeratorRelativeGerm a k x (N.germ V x hx η) =
      (P a).germ V x hx (chartHolomorphicTopClass a V (affinePoleOnOpen a 5 k V η)) := by
  exact ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkFunctor_map_germ V x hx (chartPoleNumeratorRelativeMap a k)) η

/-- The native ordinary realization on numerator germs annihilates the
full image of the local simple-pole differential. -/
theorem chartPoleNumeratorRelativeGerm_simplePoleDifferential (a : AmbientChartIndex) {x : X}
    (V : Opens X) (hx : x ∈ V) (η : Holomorphic.DeRhamComplex.forms AmbientModel V 4) :
    chartPoleNumeratorRelativeGerm a 2 x (N.germ V x hx
      (affinePoleDifferentialNumeratorOnOpen a 4 V η)) = 0 := by
  rw [chartPoleNumeratorRelativeGerm_germ, chartDoublePoleDifferential_relativeClass_eq_zero, map_zero]

#print axioms chartHolomorphicTopClass_restrict
#print axioms chartPoleNumeratorRelativeGerm
#print axioms chartPoleNumeratorRelativeGerm_simplePoleDifferential

end

end MumfordUpstream.CubicAmbientTopology
