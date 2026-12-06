import MumfordUpstream.ProjectiveSimplicialRestriction
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality
import OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexDifferential

/-! The restriction kernel of the actual simplicial de Rham augmentation
is detected in its zeroth smooth projective component. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open CategoryTheory
open OAI
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions
open OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexAugmentation.DoubleComplex
open OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexDifferential.DoubleComplex
open OAI.AlgebraicTopology.DeRham.Comparison.DoubleComplexProjections.DoubleComplex
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 3200000

variable (S : SimplicialObject SmoothProjectiveSchemeCat)
  (X : SmoothProjectivePresentation)
  (f : (projectionCover S).toOver ⟶ X.toOver)
  (hAug : simplicialProjectiveAugmentation S X f ≫ (projectiveDeRhamDoubleComplex S).d 0 1 = 0)

private abbrev total := (projectiveDeRhamDoubleComplex S).total (ComplexShape.up ℕ)

private abbrev augment := augmentationToTotal _ (simplicialProjectiveAugmentation S X f) hAug

def projectiveSimplicialRestriction (n : ℕ) :
    X.complexCohomology n →ₗ[ℂ] (total S).homology n :=
  (HomologicalComplex.homologyMap (augment S X f hAug) n).hom.comp
    (X.deRhamBettiEquiv n).symm.toLinearMap

private def componentCocycle (X : SmoothProjectivePresentation) (n : ℕ)
    (x : X.componentClosedForms n) : cochainCocycles X.componentDeRhamComplex n :=
  ⟨x.val, by simpa only [← X.componentClosedForms_eq_cochainCocycles] using x.property⟩

private theorem componentDeRhamClass_eq_cochainClass (X : SmoothProjectivePresentation)
    (n : ℕ) (x : X.componentClosedForms n) :
    X.componentDeRhamClass n x = cochainClass X.componentDeRhamComplex n (componentCocycle X n x) := by
  apply (X.componentDeRhamCohomologyEquiv n).injective
  funext i
  rw [X.componentDeRhamCohomologyEquiv_class, X.componentDeRhamCohomologyEquiv_apply,
    cochainClass_naturality,cochainClass_eq_homologyπ]
  let V := X.componentVariety i
  let K := ManifoldDeRham.manifoldDeRhamComplex V.analyticModel V.analyticSpace
  let iso := ClassRepresentatives.manifoldDeRhamClosedFormsIso V.analyticModel V.analyticSpace n
  let y := cochainCocycleMap (X.componentDeRhamProjection i) n (componentCocycle X n x)
  let z := (K.sc n).moduleCatCyclesIso.inv y
  have hForm : iso.hom z = X.componentClosedFormsEquiv n x i := by
    apply Subtype.ext
    have hMem := ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles y
    change K.iCycles n z = y.val at hMem
    change (iso.hom z).val = y.val
    rw [ClosedPullback.manifoldDeRhamClosedFormsIso_hom_coe]
    exact hMem
  have ht := ConcreteCategory.congr_hom
    (ClassRepresentatives.manifoldDeRhamClosedFormsIso_comp_class V.analyticModel V.analyticSpace n) z
  change V.deRhamClass n (iso.hom z) = K.homologyπ n z at ht
  rw [hForm] at ht
  exact ht

section
variable
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]

theorem projectiveSimplicialRestriction_eq_zero_iff (n : ℕ) (a : X.complexCohomology (n+1+1)) :
    projectiveSimplicialRestriction S X f hAug (n+1+1) a = 0 ↔
      schemeBettiMap (ModuleCat.of ℂ ℂ) (n+1+1) f a = 0 := by
  let m := n+1+1
  let V : SmoothProjectivePresentation := projectionCover S
  let e := augment S X f hAug
  let L := projectiveDeRhamDoubleComplex S
  let T := total S
  obtain ⟨b,rfl⟩ := componentHarmonicBettiClass_surjective X (n+1) a
  let a₀ := componentHarmonicToClosed X (n+1) b
  let y := cochainCocycleMap e m (componentCocycle X m a₀)
  have hEval : projectiveSimplicialRestriction S X f hAug m
      (componentHarmonicBettiClass X (n+1) b) =
      cochainClass T m y := by
    change (HomologicalComplex.homologyMap e m)
      ((X.deRhamBettiEquiv m).symm (X.deRhamBettiEquiv m (X.componentDeRhamClass m a₀))) = _
    rw [LinearEquiv.symm_apply_apply,componentDeRhamClass_eq_cochainClass,cochainClass_naturality]
  rw [hEval]
  have hZero : cochainClass T m (0 : cochainCocycles T m) = 0 := map_zero _
  rw [← hZero,cochainClass_eq_iff_exists_succ]
  simp only [Submodule.coe_zero,sub_zero]
  constructor
  · rintro ⟨u,hu⟩
    have hd := project_d_zero_succ L (n+1) (n+1) (Nat.zero_add m) u
    rw [show (L.total (ComplexShape.up ℕ)).d (n+1) m u = e.f m b.val from hu,
      πTotal_augmentationToTotal_apply] at hd
    change componentSmoothPullback f m b.val = V.componentDeRhamComplex.d (n+1) m
      (πTotal L 0 (n+1) (n+1) (Nat.zero_add (n+1)) u) at hd
    rw [V.componentDeRhamComplex_d_apply] at hd
    change schemeBettiMap (ModuleCat.of ℂ ℂ) m f (X.closedFormBettiClass m a₀) = 0
    rw [← componentClosedPullback_Betti_class f m a₀]
    change V.deRhamBettiEquiv m (V.componentDeRhamClass m (componentClosedPullback f m a₀)) = 0
    rw [← map_zero (V.deRhamBettiEquiv m)]
    apply congrArg (V.deRhamBettiEquiv m)
    rw [V.componentDeRhamClass_eq_zero_iff, V.mem_componentExactForms_iff]
    intro c
    exact ⟨_, (congrFun hd c).symm⟩
  · exact harmonicRestriction_simplicial_total_boundary S X f hAug n b
end

#print axioms projectiveSimplicialRestriction_eq_zero_iff

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
