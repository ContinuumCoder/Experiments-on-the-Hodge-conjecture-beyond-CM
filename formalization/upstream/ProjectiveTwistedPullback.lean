import MumfordUpstream.ProjectiveTwistedExactComplex
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral.ComponentFactor
import OAI.AlgebraicTopology.DeRham.Comparison.ProjectivePurePullback

/-! Naturality of the twisted differential on the actual analytic component
forms of smooth projective schemes. -/

namespace MumfordUpstream.ProjectiveClosedRotationCodifferential

open CategoryTheory _root_.AlgebraicGeometry
open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Component
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentRotation.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Projectors.Constructions
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff _root_.Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1200
set_option maxHeartbeats 2900000

variable {X Y : SmoothProjectivePresentation} (f : X.toOver ⟶ Y.toOver)

private abbrev onComponent (i : irreducibleComponents X.carrier) :=
  Image.inclusion X i ≫ f

abbrev imageComponent (i : irreducibleComponents X.carrier) : irreducibleComponents Y.carrier := by
  letI : IsIntegral (X.componentVariety i).toOver.left := (X.componentVariety i).property
  exact ComponentFactor.component Y (onComponent f i).left

abbrev componentMorphism (i : irreducibleComponents X.carrier) :
    (X.componentVariety i).toOver ⟶ (Y.componentVariety (imageComponent f i)).toOver := by
  letI : IsIntegral (X.componentVariety i).presentation.carrier := (X.componentVariety i).property
  exact ComponentFactor.overMap Y (onComponent f i)

def componentSmoothPullback (n : ℕ) : Y.componentForms n →ₗ[ℂ] X.componentForms n :=
  LinearMap.pi fun i =>
    let φ := componentMorphism f i
    (Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map φ)
      ((X.componentVariety i).real_contMDiff_map φ ∞)).comp
        (LinearMap.proj (imageComponent f i))

theorem componentSmoothPullback_d (n : ℕ) (a : Y.componentForms n) :
    componentSmoothPullback f (n+1) (Y.componentExteriorDerivative n a) =
      X.componentExteriorDerivative n (componentSmoothPullback f n a) := by
  funext i
  let φ := componentMorphism f i
  exact (Algebra.SmoothManifoldForm.d_pullback (schemeComplexPoints.map φ)
    ((X.componentVariety i).real_contMDiff_map φ ∞) (a (imageComponent f i))).symm

theorem componentSmoothPullback_pure {n : ℕ} (b : Bidegree n) (a : Y.componentForms n)
    (ha : a ∈ pureFormsAt Y n b) :
    componentSmoothPullback f n a ∈ pureFormsAt X n b := by
  rcases b with ⟨⟨p,q⟩,rfl⟩
  change a ∈ Y.componentPureForms p q at ha
  change componentSmoothPullback f (p+q) a ∈ X.componentPureForms p q
  rw [X.mem_componentPureForms_iff]
  intro i
  let φ := componentMorphism f i
  exact ManifoldBidegree.HasManifoldBidegree.pullback
    ((Y.mem_componentPureForms_iff p q a).mp ha (imageComponent f i))
    (schemeComplexPoints.map φ) ((X.componentVariety i).complex_contMDiff_map φ ∞)

theorem componentSmoothPullback_rotation (n : ℕ) (a : Y.componentForms n) :
    componentSmoothPullback f n (componentRotation Y n a) =
      componentRotation X n (componentSmoothPullback f n a) := by
  have hPure (b : Bidegree n) (v : Y.componentForms n) (hv : v ∈ pureFormsAt Y n b) :
      componentSmoothPullback f n (componentRotation Y n v) =
        componentRotation X n (componentSmoothPullback f n v) := by
    rw [componentRotation_pure Y n b v hv,
      componentRotation_pure X n b _ (componentSmoothPullback_pure f b v hv), map_smul]
  rw [← sum_componentProjection Y n a]
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun b _ => hPure b _ (componentProjection_pure Y n b a))

theorem componentSmoothPullback_twistedDifferential (n : ℕ) (a : Y.componentForms n) :
    componentSmoothPullback f (n+1) (componentTwistedDerivative Y n a) =
      componentTwistedDerivative X n (componentSmoothPullback f n a) := by
  change componentSmoothPullback f (n+1)
      (componentRotation Y (n+1) (Y.componentExteriorDerivative n a) -
        Y.componentExteriorDerivative n (componentRotation Y n a)) =
    componentRotation X (n+1) (X.componentExteriorDerivative n (componentSmoothPullback f n a)) -
      X.componentExteriorDerivative n (componentRotation X n (componentSmoothPullback f n a))
  simp only [map_sub, componentSmoothPullback_rotation, componentSmoothPullback_d]

theorem componentMorphism_fac (i : irreducibleComponents X.carrier) :
    componentMorphism f i ≫ Image.inclusion Y (imageComponent f i) =
      Image.inclusion X i ≫ f := by
  exact ComponentFactor.overMap_fac Y (onComponent f i)

private theorem componentSmoothPullback_apply_of_factor (n : ℕ) (a : Y.componentForms n)
    (i : irreducibleComponents X.carrier) (j : irreducibleComponents Y.carrier)
    (g : (X.componentVariety i).toOver ⟶ (Y.componentVariety j).toOver)
    (hg : g ≫ Image.inclusion Y j = Image.inclusion X i ≫ f) :
    componentSmoothPullback f n a i =
      Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map g)
        ((X.componentVariety i).real_contMDiff_map g ∞) (a j) := by
  have he : imageComponent f i = j := by
    by_contra h
    let x : (X.componentVariety i).carrier := genericPoint (X.componentVariety i).carrier
    have hPoint := congrArg (fun v : (X.componentVariety i).toOver ⟶ Y.toOver => v.left x)
      ((componentMorphism_fac f i).trans hg.symm)
    have hDisjoint := Y.componentInclusionsOfStalkDomains_disjoint Y.stalk_isDomain h
    change Disjoint (Y.componentInclusion (imageComponent f i)).opensRange
      (Y.componentInclusion j).opensRange at hDisjoint
    rw [← TopologicalSpace.Opens.coe_disjoint] at hDisjoint
    change Disjoint (Set.range (Y.componentInclusion (imageComponent f i)))
      (Set.range (Y.componentInclusion j)) at hDisjoint
    change Y.componentInclusion (imageComponent f i) ((componentMorphism f i).left x) =
      Y.componentInclusion j (g.left x) at hPoint
    exact (Set.disjoint_left.mp hDisjoint) ⟨_,rfl⟩ ⟨_,hPoint.symm⟩
  subst j
  have hg' : componentMorphism f i = g := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (Y.componentInclusion (imageComponent f i))).1
    exact congrArg Over.Hom.left ((componentMorphism_fac f i).trans hg.symm)
  rw [← hg']
  rfl

theorem componentSmoothPullback_id (X : SmoothProjectivePresentation)
    (n : ℕ) (a : X.componentForms n) :
    componentSmoothPullback (𝟙 X.toOver) n a = a := by
  funext i
  rw [componentSmoothPullback_apply_of_factor (𝟙 X.toOver) n a i i (𝟙 _)
    (by simp)]
  exact Algebra.SmoothManifoldForm.pullback_id (a i)

theorem componentSmoothPullback_comp {Z : SmoothProjectivePresentation}
    (g : Y.toOver ⟶ Z.toOver) (n : ℕ) (a : Z.componentForms n) :
    componentSmoothPullback (f ≫ g) n a =
      componentSmoothPullback f n (componentSmoothPullback g n a) := by
  funext i
  let j := imageComponent f i
  let k := imageComponent g j
  let φ := componentMorphism f i
  let ψ := componentMorphism g j
  have hFac : φ ≫ ψ ≫ Image.inclusion Z k = Image.inclusion X i ≫ f ≫ g := by
    calc
      _ = φ ≫ Image.inclusion Y j ≫ g := by rw [componentMorphism_fac]
      _ = _ := by rw [← Category.assoc, show φ ≫ Image.inclusion Y j = Image.inclusion X i ≫ f from
        componentMorphism_fac f i, Category.assoc]
  have hFac' : (φ ≫ ψ) ≫ Image.inclusion Z k = Image.inclusion X i ≫ (f ≫ g) :=
    (Category.assoc φ ψ (Image.inclusion Z k)).trans hFac
  rw [componentSmoothPullback_apply_of_factor (f ≫ g) n a i k (φ ≫ ψ) hFac']
  let hφ := (X.componentVariety i).real_contMDiff_map φ ∞
  let hψ := (Y.componentVariety j).real_contMDiff_map ψ ∞
  let hComp := (X.componentVariety i).real_contMDiff_map (φ ≫ ψ) ∞
  change Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map (φ ≫ ψ)) hComp (a k) =
    Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map φ) hφ
      (Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map ψ) hψ (a k))
  have hm : (schemeComplexPoints.map (φ ≫ ψ) : (X.componentVariety i).analyticSpace → _) =
      (schemeComplexPoints.map ψ) ∘ (schemeComplexPoints.map φ) := by
    funext x
    exact schemeComplexPoints.map_comp φ ψ x
  have hCongr (l r : (X.componentVariety i).analyticSpace → (Z.componentVariety k).analyticSpace)
      (hl : ContMDiff 𝓘(ℝ, (X.componentVariety i).analyticModel)
        𝓘(ℝ, (Z.componentVariety k).analyticModel) ∞ l)
      (hr : ContMDiff 𝓘(ℝ, (X.componentVariety i).analyticModel)
        𝓘(ℝ, (Z.componentVariety k).analyticModel) ∞ r) (he : l = r) :
      Algebra.SmoothManifoldForm.pullback l hl (a k) =
        Algebra.SmoothManifoldForm.pullback r hr (a k) := by
    subst r
    rfl
  exact (hCongr _ _ hComp (hψ.comp hφ) hm).trans
    (Algebra.SmoothManifoldForm.pullback_comp _ hφ _ hψ (a k))

#print axioms componentSmoothPullback_d
#print axioms componentSmoothPullback_pure
#print axioms componentSmoothPullback_twistedDifferential
#print axioms componentSmoothPullback_id
#print axioms componentSmoothPullback_comp

end
end MumfordUpstream.ProjectiveClosedRotationCodifferential
