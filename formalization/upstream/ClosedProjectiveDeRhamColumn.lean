import MumfordUpstream.ProjectiveTwistedPullback
import MumfordUpstream.ClosedStratumDeRhamResolution
import MumfordUpstream.ManifoldDeRhamClosedRestriction
import MumfordUpstream.ManifoldDeRhamClosedAugmentation
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! The de Rham column of a projective stratum over the ambient complex
space, as the product of its actual component direct images. -/

namespace MumfordUpstream.ClosedProjectiveDeRhamColumn

open CategoryTheory Limits TopologicalSpace Topology
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantPullbackNormalization
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Component
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Opposite
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open scoped ContDiff _root_.Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

abbrev FormSheaves (X : TopCat.{0}) := X.Sheaf (ModuleCat.{0} ℂ)
abbrev SheafCochains (X : TopCat.{0}) := CochainComplex (FormSheaves X) ℕ

instance formSheavesLinear (X : TopCat.{0}) : Linear ℂ (FormSheaves X) :=
  inferInstanceAs (Linear ℂ (ComplexSheaves X))

private abbrev Variety := OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

private abbrev push {X Y : TopCat.{0}} (u : X ⟶ Y) : FormSheaves X ⥤ FormSheaves Y :=
  sheafDirectImage u

local instance {X Y : TopCat.{0}} (u : X ⟶ Y) : (push u).Additive := sheafDirectImageAdditive u

private instance pushPreservesZero {X Y : TopCat.{0}} (u : X ⟶ Y) : (push u).PreservesZeroMorphisms where
  map_zero := by
    intro F G
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    rfl

private abbrev basePoints (W : Variety) := schemeComplexPointsFunctor.obj W.toOver

def componentPointsMap {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) : TopCat.of (P.componentVariety i).analyticSpace ⟶ basePoints W :=
  schemeComplexPointsFunctor.map (Image.inclusion P i ≫ f)

private def pushedDeRham {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {X : TopCat.{0}}
    (u : TopCat.of M ⟶ X) : SheafCochains X := by
  letI := pushPreservesZero u
  exact ((push u).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (SheafDeRham.manifoldDeRhamSheafComplex E M)

section SmoothPullback

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] {X : TopCat.{0}}

private abbrev topMap (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) :
    TopCat.of M ⟶ TopCat.of N := TopCat.ofHom ⟨g,hg.continuous⟩

private def pushedPullback (u : TopCat.of N ⟶ X) (g : M → N)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) :
    pushedDeRham (E := F) u ⟶ pushedDeRham (E := E) (topMap g hg ≫ u) := by
  letI := pushPreservesZero u
  exact ((push u).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (Mumford.ManifoldDeRhamClosedRestriction.deRhamSheafDirectImage g hg)

private theorem pushedPullback_comp {G L : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L] [ChartedSpace G L]
    [IsManifold 𝓘(ℝ,G) ∞ L] (u : TopCat.of N ⟶ X)
    (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g)
    (k : L → M) (hk : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ k) :
    pushedPullback u g hg ≫ pushedPullback (topMap g hg ≫ u) k hk =
      pushedPullback u (g ∘ k) (hg.comp hk) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let V := (Opens.map u).obj U.unop
  change Mumford.ManifoldDeRhamClosedRestriction.openPullback k hk
      ((Opens.map (topMap g hg)).obj V) n
      (Mumford.ManifoldDeRhamClosedRestriction.openPullback g hg V n a) =
    Mumford.ManifoldDeRhamClosedRestriction.openPullback (g ∘ k) (hg.comp hk) V n a
  exact (Mumford.ManifoldDeRhamClosedRestriction.openPullback_comp g hg k hk V n a).symm

private theorem pushedPullback_id (u : TopCat.of N ⟶ X) :
    pushedPullback u id (contMDiff_id (I := 𝓘(ℝ,F))) = 𝟙 (pushedDeRham (E := F) u) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change Mumford.ManifoldDeRhamClosedRestriction.openPullback id
    (contMDiff_id (I := 𝓘(ℝ,F))) ((Opens.map u).obj U.unop) n a = a
  apply Open.SmoothOpenManifoldForm.ext
  intro x
  rw [Mumford.ManifoldDeRhamClosedRestriction.openPullback_apply, mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private def pushedPullbackOver (u : TopCat.of N ⟶ X) (v : TopCat.of M ⟶ X) (g : M → N)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (h : topMap g hg ≫ u = v) :
    pushedDeRham (E := F) u ⟶ pushedDeRham (E := E) v :=
  pushedPullback u g hg ≫ eqToHom (congrArg (pushedDeRham (E := E)) h)

private theorem pushedPullbackOver_comp {G L : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L] [ChartedSpace G L]
    [IsManifold 𝓘(ℝ,G) ∞ L] (u : TopCat.of N ⟶ X) (v : TopCat.of M ⟶ X) (w : TopCat.of L ⟶ X)
    (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g)
    (k : L → M) (hk : ContMDiff 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ k)
    (h : topMap g hg ≫ u = v) (hk' : topMap k hk ≫ v = w)
    (hh : topMap (g ∘ k) (hg.comp hk) ≫ u = w) :
    pushedPullbackOver u v g hg h ≫ pushedPullbackOver v w k hk hk' =
      pushedPullbackOver u w (g ∘ k) (hg.comp hk) hh := by
  subst v
  subst w
  simpa only [pushedPullbackOver,eqToHom_refl,Category.comp_id] using pushedPullback_comp u g hg k hk

private def pushedFormHom (u : TopCat.of N ⟶ X) (n : ℕ)
    (a : Algebra.SmoothManifoldForm F N n) :
    standardConstantSheaf X ⟶ (pushedDeRham (E := F) u).X n := by
  refine (constantHomSectionsLinearEquiv ((pushedDeRham (E := F) u).X n)).symm ?_
  change Open.SmoothOpenManifoldForm F ((Opens.map u).obj ⊤) n
  exact a.onOpen _

private theorem pushedFormHom_pullback (u : TopCat.of N ⟶ X) (v : TopCat.of M ⟶ X)
    (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g)
    (h : topMap g hg ≫ u = v) (n : ℕ) (a : Algebra.SmoothManifoldForm F N n) :
    pushedFormHom u n a ≫ (pushedPullbackOver u v g hg h).f n =
      pushedFormHom v n (Algebra.SmoothManifoldForm.pullback g hg a) := by
  subst v
  simp only [pushedPullbackOver,eqToHom_refl,Category.comp_id,pushedFormHom]
  rw [constantHomSectionsLinearEquiv_symm_naturality]
  apply congrArg ((constantHomSectionsLinearEquiv _).symm)
  change Mumford.ManifoldDeRhamClosedRestriction.openPullback g hg ((Opens.map u).obj ⊤) n
    (a.onOpen ((Opens.map u).obj ⊤)) =
      (Algebra.SmoothManifoldForm.pullback g hg a).onOpen _
  exact Mumford.ManifoldDeRhamClosedRestriction.openPullback_onOpen g hg _ n a

private abbrev pushedConstants {T : Type} [TopologicalSpace T] (u : TopCat.of T ⟶ X) :=
  (push u).obj (locallyConstantSheaf (TopCat.of T))

private def pushedConstantPullbackOver (u : TopCat.of N ⟶ X) (v : TopCat.of M ⟶ X)
    (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (h : topMap g hg ≫ u = v) :
    pushedConstants u ⟶ pushedConstants v :=
  (push u).map (locallyConstantDirectImage (topMap g hg)) ≫ eqToHom (congrArg pushedConstants h)

private theorem pushedConstantPullbackOver_deRham (u : TopCat.of N ⟶ X) (v : TopCat.of M ⟶ X)
    (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (h : topMap g hg ≫ u = v) :
    (push u).map (LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf F N) ≫
      (pushedPullbackOver u v g hg h).f 0 =
    pushedConstantPullbackOver u v g hg h ≫
      (push v).map (LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf E M) := by
  subst v
  simp only [pushedConstantPullbackOver,pushedPullbackOver,eqToHom_refl,Category.comp_id]
  change (push u).map (LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf F N) ≫
      (push u).map ((Mumford.ManifoldDeRhamClosedRestriction.deRhamSheafDirectImage g hg).f 0) =
    (push u).map (locallyConstantDirectImage (topMap g hg)) ≫
      (push u).map ((push (topMap g hg)).map (LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf E M))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg ((push u).map) (Mumford.ManifoldDeRhamClosedAugmentation.augmentation_natural g hg)

private def preimageMap (u : TopCat.of N ⟶ X) (v : TopCat.of M ⟶ X)
    (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (h : topMap g hg ≫ u = v)
    (U : Opens X) : C((Opens.map v).obj U,(Opens.map u).obj U) := by
  have hx (x : (Opens.map v).obj U) : g x.val ∈ (Opens.map u).obj U := by
    change (topMap g hg ≫ u) x.val ∈ U
    exact h.symm ▸ x.property
  exact ⟨fun x => ⟨g x.val,hx x⟩, (hg.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem pushedConstantPullbackOver_apply (u : TopCat.of N ⟶ X) (v : TopCat.of M ⟶ X)
    (g : M → N) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (h : topMap g hg ≫ u = v)
    (U : Opens X) (a : LocallyConstant ((Opens.map u).obj U) ℂ) :
    ((pushedConstantPullbackOver u v g hg h).hom.app (op U)).hom a =
      a.comap (preimageMap u v g hg h U) := by
  subst v
  simp only [pushedConstantPullbackOver,eqToHom_refl,Category.comp_id]
  rfl

end SmoothPullback

def componentColumn {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) : SheafCochains (basePoints W) :=
  pushedDeRham (E := (P.componentVariety i).analyticModel) (componentPointsMap f i)

abbrev column {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver) :
    SheafCochains (basePoints W) := ∏ᶜ componentColumn f

private theorem componentPoints_fac {W : Variety} {P Q : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) (j : irreducibleComponents Q.carrier)
    (v : (P.componentVariety i).toOver ⟶ (Q.componentVariety j).toOver)
    (h : v ≫ (Image.inclusion Q j ≫ q) = Image.inclusion P i ≫ p) :
    schemeComplexPointsFunctor.map v ≫ componentPointsMap q j = componentPointsMap p i := by
  unfold componentPointsMap
  rw [← schemeComplexPointsFunctor.map_comp,h]

private def factorPullback {W : Variety} {P Q : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) (j : irreducibleComponents Q.carrier)
    (v : (P.componentVariety i).toOver ⟶ (Q.componentVariety j).toOver)
    (h : v ≫ (Image.inclusion Q j ≫ q) = Image.inclusion P i ≫ p) :
    componentColumn q j ⟶ componentColumn p i :=
  pushedPullbackOver (componentPointsMap q j) (componentPointsMap p i) (schemeComplexPoints.map v)
    ((P.componentVariety i).real_contMDiff_map v ∞) (componentPoints_fac p q i j v h)

def columnPullback {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) : column q ⟶ column p :=
  Pi.lift fun i => Pi.π (componentColumn q) (imageComponent f i) ≫
    factorPullback p q i (imageComponent f i) (componentMorphism f i) (by
      rw [← Category.assoc, componentMorphism_fac, Category.assoc,h])

@[reassoc, simp]
theorem columnPullback_component {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) :
    columnPullback f p q h ≫ Pi.π (componentColumn p) i =
      Pi.π (componentColumn q) (imageComponent f i) ≫
        factorPullback p q i (imageComponent f i) (componentMorphism f i) (by
          rw [← Category.assoc, componentMorphism_fac, Category.assoc,h]) :=
  Pi.lift_comp_π _ _

private theorem columnPullback_component_of_factor {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) (j : irreducibleComponents Q.carrier)
    (v : (P.componentVariety i).toOver ⟶ (Q.componentVariety j).toOver)
    (hv : v ≫ Image.inclusion Q j = Image.inclusion P i ≫ f) :
    columnPullback f p q h ≫ Pi.π (componentColumn p) i =
      Pi.π (componentColumn q) j ≫ factorPullback p q i j v (by rw [← Category.assoc,hv,Category.assoc,h]) := by
  have hj : imageComponent f i = j := by
    by_contra hj
    let x : (P.componentVariety i).carrier := genericPoint (P.componentVariety i).carrier
    have hPoint := congrArg (fun a : (P.componentVariety i).toOver ⟶ Q.toOver => a.left x)
      ((componentMorphism_fac f i).trans hv.symm)
    have hDisjoint := Q.componentInclusionsOfStalkDomains_disjoint Q.stalk_isDomain hj
    change Disjoint (Q.componentInclusion (imageComponent f i)).opensRange (Q.componentInclusion j).opensRange at hDisjoint
    rw [← Opens.coe_disjoint] at hDisjoint
    change Disjoint (Set.range (Q.componentInclusion (imageComponent f i)))
      (Set.range (Q.componentInclusion j)) at hDisjoint
    change Q.componentInclusion (imageComponent f i) ((componentMorphism f i).left x) =
      Q.componentInclusion j (v.left x) at hPoint
    exact (Set.disjoint_left.mp hDisjoint) ⟨_,rfl⟩ ⟨_,hPoint.symm⟩
  subst j
  have hv' : componentMorphism f i = v := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (Q.componentInclusion (imageComponent f i))).1
    exact congrArg Over.Hom.left ((componentMorphism_fac f i).trans hv.symm)
  subst v
  exact columnPullback_component f p q h i

private theorem factorPullback_comp {W : Variety} {P Q R : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver) (r : R.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) (j : irreducibleComponents Q.carrier) (k : irreducibleComponents R.carrier)
    (u : (P.componentVariety i).toOver ⟶ (Q.componentVariety j).toOver)
    (v : (Q.componentVariety j).toOver ⟶ (R.componentVariety k).toOver)
    (hu : u ≫ (Image.inclusion Q j ≫ q) = Image.inclusion P i ≫ p)
    (hv : v ≫ (Image.inclusion R k ≫ r) = Image.inclusion Q j ≫ q)
    (h : (u ≫ v) ≫ (Image.inclusion R k ≫ r) = Image.inclusion P i ≫ p) :
    factorPullback q r j k v hv ≫ factorPullback p q i j u hu = factorPullback p r i k (u ≫ v) h := by
  let E := (P.componentVariety i).analyticModel
  let G := (R.componentVariety k).analyticModel
  let M := (P.componentVariety i).analyticSpace
  let L := (R.componentVariety k).analyticSpace
  have he : (schemeComplexPoints.map (u ≫ v) : M → L) =
      schemeComplexPoints.map v ∘ schemeComplexPoints.map u := by
    funext x
    exact schemeComplexPoints.map_comp u v x
  have hCongr (g₁ g₂ : M → L)
      (hg₁ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ g₁) (hg₂ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ g₂)
      (e₁ : topMap g₁ hg₁ ≫ componentPointsMap r k = componentPointsMap p i)
      (e₂ : topMap g₂ hg₂ ≫ componentPointsMap r k = componentPointsMap p i)
      (hh : g₁ = g₂) :
      pushedPullbackOver (componentPointsMap r k) (componentPointsMap p i) g₁ hg₁ e₁ =
        pushedPullbackOver (componentPointsMap r k) (componentPointsMap p i) g₂ hg₂ e₂ := by
    subst g₂
    rfl
  let h₀ := componentPoints_fac p r i k (u ≫ v) h
  let hg₀ := (P.componentVariety i).real_contMDiff_map (u ≫ v) ∞
  let hg₁ := ((Q.componentVariety j).real_contMDiff_map v ∞).comp
    ((P.componentVariety i).real_contMDiff_map u ∞)
  let h₁ : topMap _ hg₁ ≫ componentPointsMap r k = componentPointsMap p i := by
    change schemeComplexPointsFunctor.map u ≫
      (schemeComplexPointsFunctor.map v ≫ componentPointsMap r k) = componentPointsMap p i
    rw [componentPoints_fac q r j k v hv,componentPoints_fac p q i j u hu]
  change _ = pushedPullbackOver (componentPointsMap r k) (componentPointsMap p i) _ hg₀ h₀
  rw [hCongr _ _ hg₀ hg₁ h₀ h₁ he]
  exact pushedPullbackOver_comp _ _ _ _ _ _ _
    (componentPoints_fac q r j k v hv) (componentPoints_fac p q i j u hu) h₁

theorem columnPullback_comp {W : Variety} {P Q R : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver) (r : R.toOver ⟶ W.toOver)
    (f : P.toOver ⟶ Q.toOver) (g : Q.toOver ⟶ R.toOver) (hf : f ≫ q = p) (hg : g ≫ r = q) :
    columnPullback g q r hg ≫ columnPullback f p q hf =
      columnPullback (f ≫ g) p r (by rw [Category.assoc,hg,hf]) := by
  apply Pi.hom_ext
  intro i
  let j := imageComponent f i
  let k := imageComponent g j
  let u := componentMorphism f i
  let v := componentMorphism g j
  have hfac : (u ≫ v) ≫ Image.inclusion R k = Image.inclusion P i ≫ (f ≫ g) := by
    rw [Category.assoc, show v ≫ Image.inclusion R k = Image.inclusion Q j ≫ g from componentMorphism_fac g j,
      ← Category.assoc, show u ≫ Image.inclusion Q j = Image.inclusion P i ≫ f from componentMorphism_fac f i,
      Category.assoc]
  rw [Category.assoc,columnPullback_component, ← Category.assoc,columnPullback_component,
    Category.assoc, factorPullback_comp]
  exact (columnPullback_component_of_factor (f ≫ g) p r _ i k (u ≫ v) hfac).symm

theorem columnPullback_id {W : Variety} {P : SmoothProjectivePresentation} (p : P.toOver ⟶ W.toOver) :
    columnPullback (𝟙 P.toOver) p p (Category.id_comp p) = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  have he : factorPullback p p i i (𝟙 _) (by rw [Category.id_comp]) = 𝟙 (componentColumn p i) := by
    let g := schemeComplexPoints.map (𝟙 (P.componentVariety i).toOver)
    have hgid : g = id := by
      funext x
      change schemeComplexPoints.map (𝟙 (P.componentVariety i).toOver) x = x
      rw [schemeComplexPoints.map_id]
    let hSmooth := (P.componentVariety i).real_contMDiff_map (𝟙 _) ∞
    let hu := componentPointsMap p i
    change pushedPullbackOver hu hu g hSmooth _ = _
    have hy (k : (P.componentVariety i).analyticSpace → (P.componentVariety i).analyticSpace)
        (hk : ContMDiff 𝓘(ℝ,(P.componentVariety i).analyticModel) 𝓘(ℝ,(P.componentVariety i).analyticModel) ∞ k)
        (h : topMap k hk ≫ hu = hu) (he : k = id) :
        pushedPullbackOver hu hu k hk h = 𝟙 _ := by
      subst k
      simpa only [pushedPullbackOver,eqToHom_refl,Category.comp_id] using pushedPullback_id hu
    exact hy g hSmooth _ hgid
  calc
    _ = Pi.π (componentColumn p) i ≫ factorPullback p p i i (𝟙 _) (by rw [Category.id_comp]) :=
      columnPullback_component_of_factor _ _ _ _ i i (𝟙 _) (by simp)
    _ = Pi.π (componentColumn p) i := by rw [he,Category.comp_id]
    _ = _ := (Category.id_comp _).symm

/-- Finite products of the actual closed-stratum resolutions preserve
their quasi-isomorphisms. -/
theorem quasiIso_piMap {X : TopCat.{0}} {I : Type} [Finite I]
    {K L : I → SheafCochains X} (a : ∀ i, K i ⟶ L i) [∀ i, QuasiIso (a i)] :
    QuasiIso (Limits.Pi.map a) := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (FormSheaves X) (ComplexShape.up ℕ) n
  change IsIso (H.map (Limits.Pi.map a))
  let : PreservesLimit (Discrete.functor K) H := preservesProduct_of_preservesBiproduct H
  let : PreservesLimit (Discrete.functor L) H := preservesProduct_of_preservesBiproduct H
  have h : H.map (Limits.Pi.map a) ≫ piComparison H L = piComparison H K ≫ Limits.Pi.map (fun i => H.map (a i)) := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc,piComparison_comp_π, ← H.map_comp, Pi.map_π,
      piComparison_comp_π_assoc]
  let : ∀ i, IsIso (H.map (a i)) := fun i =>
    (quasiIsoAt_iff_isIso_homologyMap (a i) n).mp inferInstance
  let : IsIso (H.map (Limits.Pi.map a) ≫ piComparison H L) := h.symm ▸ inferInstance
  have he : H.map (Limits.Pi.map a) =
      (H.map (Limits.Pi.map a) ≫ piComparison H L) ≫ inv (piComparison H L) := by simp
  exact he.symm ▸ inferInstance

/-- A global form on one component gives the actual constant-sheaf
section of its pushed-forward forms. -/
def componentFormHom {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) (n : ℕ) (a : P.componentForms n) :
    standardConstantSheaf (basePoints W) ⟶ (componentColumn f i).X n :=
  pushedFormHom (componentPointsMap f i) n (a i)

theorem componentFormHom_d {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) (n : ℕ) (a : P.componentForms n) :
    componentFormHom f i n a ≫ (componentColumn f i).d n (n+1) =
      componentFormHom f i (n+1) (P.componentExteriorDerivative n a) := by
  unfold componentFormHom componentColumn pushedFormHom
  rw [constantHomSectionsLinearEquiv_symm_naturality]
  apply congrArg ((constantHomSectionsLinearEquiv _).symm)
  unfold pushedDeRham
  rw [Functor.mapHomologicalComplex_obj_d, SheafDeRham.manifoldDeRhamSheafComplex_d]
  change Open.SmoothOpenManifoldForm.d
    ((a i).onOpen ((Opens.map (componentPointsMap f i)).obj ⊤)) =
      (Algebra.SmoothManifoldForm.d (a i)).onOpen ((Opens.map (componentPointsMap f i)).obj ⊤)
  rw [Algebra.SmoothManifoldForm.onOpen_d]

private theorem componentFormHom_pullback {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) (n : ℕ) (a : Q.componentForms n) :
    componentFormHom q (imageComponent f i) n a ≫
      (factorPullback p q i (imageComponent f i) (componentMorphism f i) (by
        rw [← Category.assoc, componentMorphism_fac, Category.assoc,h])).f n =
      componentFormHom p i n (componentSmoothPullback f n a) :=
  pushedFormHom_pullback _ _ _ _ _ n _

private abbrev sheafEval (X : TopCat.{0}) (n : ℕ) :=
  HomologicalComplex.eval (FormSheaves X) (ComplexShape.up ℕ) n

abbrev columnProjection {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (n : ℕ) (i : irreducibleComponents P.carrier) : (column f).X n ⟶ (componentColumn f i).X n :=
  (Pi.π (componentColumn f) i).f n

def columnDegreeLift {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (n : ℕ) {S : FormSheaves (basePoints W)} (g : ∀ i, S ⟶ (componentColumn f i).X n) :
    S ⟶ (column f).X n :=
  Pi.lift g ≫ inv (piComparison (sheafEval (basePoints W) n) (componentColumn f))

@[reassoc, simp]
theorem columnDegreeLift_π {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (n : ℕ) {S : FormSheaves (basePoints W)} (g : ∀ i, S ⟶ (componentColumn f i).X n)
    (i : irreducibleComponents P.carrier) :
    columnDegreeLift f n g ≫ columnProjection f n i = g i := by
  change (Pi.lift g ≫ inv (piComparison (sheafEval (basePoints W) n) (componentColumn f))) ≫
    (sheafEval (basePoints W) n).map (Pi.π (componentColumn f) i) = g i
  rw [Category.assoc, ← piComparison_comp_π, IsIso.inv_hom_id_assoc]
  exact Pi.lift_comp_π g i

theorem columnDegree_hom_ext {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (n : ℕ) {S : FormSheaves (basePoints W)} (g h : S ⟶ (column f).X n)
    (he : ∀ i, g ≫ columnProjection f n i = h ≫ columnProjection f n i) : g = h := by
  apply (cancel_mono (piComparison (sheafEval (basePoints W) n) (componentColumn f))).mp
  apply Pi.hom_ext
  intro i
  rw [Category.assoc,Category.assoc,piComparison_comp_π]
  exact he i

def columnFormHom {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (n : ℕ) (a : P.componentForms n) : standardConstantSheaf (basePoints W) ⟶ (column f).X n :=
  columnDegreeLift f n (fun i => componentFormHom f i n a)

def columnFormLinear {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (n : ℕ) : P.componentForms n →ₗ[ℂ] (standardConstantSheaf (basePoints W) ⟶ (column f).X n) where
  toFun := columnFormHom f n
  map_add' a b := by
    apply columnDegree_hom_ext
    intro i
    rw [Preadditive.add_comp]
    simp only [columnFormHom,columnDegreeLift_π]
    let e := constantHomSectionsLinearEquiv ((componentColumn f i).X n)
    change e.symm _ = e.symm _ + e.symm _
    rw [← e.symm.map_add]
    apply congrArg e.symm
    apply Open.SmoothOpenManifoldForm.ext
    intro x
    rfl
  map_smul' c a := by
    apply columnDegree_hom_ext
    intro i
    rw [RingHom.id_apply,Linear.smul_comp]
    simp only [columnFormHom,columnDegreeLift_π]
    let e := constantHomSectionsLinearEquiv ((componentColumn f i).X n)
    change e.symm _ = c • e.symm _
    rw [← e.symm.map_smul]
    apply congrArg e.symm
    apply Open.SmoothOpenManifoldForm.ext
    intro x
    rfl

theorem columnFormHom_d {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (n : ℕ) (a : P.componentForms n) :
    columnFormHom f n a ≫ (column f).d n (n+1) =
      columnFormHom f (n+1) (P.componentExteriorDerivative n a) := by
  apply columnDegree_hom_ext
  intro i
  calc
    _ = (columnFormHom f n a ≫ columnProjection f n i) ≫ (componentColumn f i).d n (n+1) := by
      rw [Category.assoc, ← (Pi.π (componentColumn f) i).comm n (n+1), Category.assoc]
    _ = componentFormHom f i (n+1) (P.componentExteriorDerivative n a) := by
      rw [columnFormHom,columnDegreeLift_π,componentFormHom_d]
    _ = _ := (columnDegreeLift_π f (n+1)
      (fun j => componentFormHom f j (n+1) (P.componentExteriorDerivative n a)) i).symm

theorem columnFormHom_pullback {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (n : ℕ) (a : Q.componentForms n) :
    columnFormHom q n a ≫ (columnPullback f p q h).f n =
      columnFormHom p n (componentSmoothPullback f n a) := by
  apply columnDegree_hom_ext
  intro i
  have hp := congrArg (fun z : column q ⟶ componentColumn p i => z.f n)
    (columnPullback_component f p q h i)
  simp only [HomologicalComplex.comp_f] at hp
  rw [Category.assoc]
  change columnFormHom q n a ≫ ((columnPullback f p q h).f n ≫ (Pi.π (componentColumn p) i).f n) = _
  rw [hp]
  have hq := columnDegreeLift_π q n (fun j => componentFormHom q j n a) (imageComponent f i)
  change columnFormHom q n a ≫ columnProjection q n (imageComponent f i) =
    componentFormHom q (imageComponent f i) n a at hq
  rw [← Category.assoc,hq]
  rw [show columnFormHom p n (componentSmoothPullback f n a) ≫ columnProjection p n i =
      componentFormHom p i n (componentSmoothPullback f n a) from columnDegreeLift_π p n _ i]
  exact componentFormHom_pullback f p q h i n a

abbrev ambientDeRham (W : Variety) : SheafCochains (basePoints W) :=
  SheafDeRham.manifoldDeRhamSheafComplex W.analyticModel W.analyticSpace

private abbrev ambientComponentMap {W : Variety} {P : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) :=
  Image.inclusion P i ≫ p

private def ambientComponentRestriction {W : Variety} {P : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) :
    ambientDeRham W ⟶ componentColumn p i :=
  Mumford.ManifoldDeRhamClosedRestriction.deRhamSheafDirectImage
    (schemeComplexPoints.map (ambientComponentMap p i))
    ((P.componentVariety i).real_contMDiff_map (ambientComponentMap p i) ∞)

def ambientRestriction {W : Variety} {P : SmoothProjectivePresentation} (p : P.toOver ⟶ W.toOver) :
    ambientDeRham W ⟶ column p :=
  Pi.lift (ambientComponentRestriction p)

@[reassoc, simp]
theorem ambientRestriction_π {W : Variety} {P : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) :
    ambientRestriction p ≫ Pi.π (componentColumn p) i = ambientComponentRestriction p i :=
  Pi.lift_comp_π _ _

private theorem ambientComponentRestriction_eq {W : Variety} {P : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) :
    ambientComponentRestriction p i =
      pushedPullbackOver (𝟙 (basePoints W)) (componentPointsMap p i)
        (schemeComplexPoints.map (ambientComponentMap p i))
        ((P.componentVariety i).real_contMDiff_map (ambientComponentMap p i) ∞) (Category.comp_id _) := by
  rfl

abbrev componentConstants {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) : FormSheaves (basePoints W) :=
  (push (componentPointsMap f i)).obj
    (locallyConstantSheaf (TopCat.of (P.componentVariety i).analyticSpace))

private theorem columnComponentAmbient {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) :
    componentMorphism f i ≫ (Image.inclusion Q (imageComponent f i) ≫ q) = Image.inclusion P i ≫ p := by
  rw [← Category.assoc,componentMorphism_fac,Category.assoc,h]

private theorem ambientComponentRestriction_comp {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) :
    ambientComponentRestriction q (imageComponent f i) ≫
      factorPullback p q i (imageComponent f i) (componentMorphism f i) (columnComponentAmbient f p q h i) =
      ambientComponentRestriction p i := by
  let v := componentMorphism f i
  let iq := ambientComponentMap q (imageComponent f i)
  let ip := ambientComponentMap p i
  have he : v ≫ iq = ip := columnComponentAmbient f p q h i
  let E := (P.componentVariety i).analyticModel
  let M := (P.componentVariety i).analyticSpace
  let u := 𝟙 (basePoints W)
  let w := componentPointsMap p i
  have hc (a b : M → W.analyticSpace)
      (ha : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W.analyticModel) ∞ a)
      (hb : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W.analyticModel) ∞ b)
      (ha' : topMap a ha ≫ u = w) (hb' : topMap b hb ≫ u = w) (hh : a = b) :
      pushedPullbackOver u w a ha ha' = pushedPullbackOver u w b hb hb' := by
    subst b
    rfl
  have he' : (schemeComplexPoints.map ip : M → W.analyticSpace) =
      schemeComplexPoints.map iq ∘ schemeComplexPoints.map v := by
    funext x
    rw [← he]
    exact schemeComplexPoints.map_comp v iq x
  let hv := (P.componentVariety i).real_contMDiff_map v ∞
  let hq := (Q.componentVariety (imageComponent f i)).real_contMDiff_map iq ∞
  let hp := (P.componentVariety i).real_contMDiff_map ip ∞
  have ha' : topMap (schemeComplexPoints.map ip) hp ≫ u = w := Category.comp_id _
  have hb' : topMap (schemeComplexPoints.map iq ∘ schemeComplexPoints.map v) (hq.comp hv) ≫ u = w := by
    change schemeComplexPointsFunctor.map v ≫ schemeComplexPointsFunctor.map iq ≫ u = w
    rw [Category.comp_id,← schemeComplexPointsFunctor.map_comp,he]
    rfl
  rw [ambientComponentRestriction_eq,ambientComponentRestriction_eq]
  rw [hc _ _ hp (hq.comp hv) ha' hb' he']
  exact pushedPullbackOver_comp _ _ _ _ _ _ _ (Category.comp_id _)
    (componentPoints_fac p q i _ _ he) hb'

theorem ambientRestriction_pullback {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) :
    ambientRestriction q ≫ columnPullback f p q h = ambientRestriction p := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, columnPullback_component, ← Category.assoc,
    ambientRestriction_π,ambientRestriction_π]
  exact ambientComponentRestriction_comp f p q h i

def ambientFormHom (W : Variety) (n : ℕ)
    (β : Algebra.SmoothManifoldForm W.analyticModel W.analyticSpace n) :
    standardConstantSheaf (basePoints W) ⟶ (ambientDeRham W).X n :=
  (constantHomSectionsLinearEquiv (ManifoldSheaf.manifoldFormSheaf W.analyticModel W.analyticSpace n)).symm
    (β.onOpen ⊤)

def ambientComponentForms {W : Variety} {P : SmoothProjectivePresentation} (p : P.toOver ⟶ W.toOver)
    (n : ℕ) (β : Algebra.SmoothManifoldForm W.analyticModel W.analyticSpace n) : P.componentForms n :=
  fun i => Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map (ambientComponentMap p i))
    ((P.componentVariety i).real_contMDiff_map (ambientComponentMap p i) ∞) β

set_option maxHeartbeats 7000000 in
theorem ambientRestriction_form {W : Variety} {P : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (n : ℕ) (β : Algebra.SmoothManifoldForm W.analyticModel W.analyticSpace n) :
    ambientFormHom W n β ≫ (ambientRestriction p).f n = columnFormHom p n (ambientComponentForms p n β) := by
  apply columnDegree_hom_ext
  intro i
  have h := congrArg (fun a : ambientDeRham W ⟶ componentColumn p i => a.f n) (ambientRestriction_π p i)
  change (ambientRestriction p).f n ≫ columnProjection p n i = (ambientComponentRestriction p i).f n at h
  rw [Category.assoc,h]
  rw [show columnFormHom p n (ambientComponentForms p n β) ≫ columnProjection p n i =
      componentFormHom p i n (ambientComponentForms p n β) from columnDegreeLift_π p n _ i]
  let φ := ambientComponentMap p i
  let hφ := (P.componentVariety i).real_contMDiff_map φ ∞
  have he := pushedFormHom_pullback (𝟙 (basePoints W)) (componentPointsMap p i)
    (schemeComplexPoints.map φ) hφ (Category.comp_id _) n β
  rw [ambientComponentRestriction_eq]
  exact he

def componentConstantPullback {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) :
    componentConstants q (imageComponent f i) ⟶ componentConstants p i :=
  pushedConstantPullbackOver (componentPointsMap q (imageComponent f i)) (componentPointsMap p i)
    (schemeComplexPoints.map (componentMorphism f i))
    ((P.componentVariety i).real_contMDiff_map (componentMorphism f i) ∞)
    (componentPoints_fac p q i _ _ (columnComponentAmbient f p q h i))

abbrev componentOpen {W : Variety} {P : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) (U : Opens (basePoints W)) :=
  (Opens.map (componentPointsMap p i)).obj U

def componentOpenMap {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) (U : Opens (basePoints W)) :
    C(componentOpen p i U,componentOpen q (imageComponent f i) U) :=
  preimageMap (componentPointsMap q (imageComponent f i)) (componentPointsMap p i)
    (schemeComplexPoints.map (componentMorphism f i))
    ((P.componentVariety i).real_contMDiff_map (componentMorphism f i) ∞)
    (componentPoints_fac p q i _ _ (columnComponentAmbient f p q h i)) U

theorem componentOpenMap_over {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) (U : Opens (basePoints W))
    (x : componentOpen p i U) :
    componentPointsMap q (imageComponent f i) (componentOpenMap f p q h i U x).val =
      componentPointsMap p i x.val :=
  congrArg (fun a : TopCat.of (P.componentVariety i).analyticSpace ⟶ basePoints W => a x.val)
    (componentPoints_fac p q i _ _ (columnComponentAmbient f p q h i))

theorem componentConstantPullback_apply {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) (U : Opens (basePoints W))
    (a : LocallyConstant (componentOpen q (imageComponent f i) U) ℂ) :
    ((componentConstantPullback f p q h i).hom.app (op U)).hom a =
      a.comap (componentOpenMap f p q h i U) :=
  pushedConstantPullbackOver_apply _ _ _ _ _ U a

def componentAugmentation {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) :
    (CochainComplex.single₀ _).obj (componentConstants f i) ⟶ componentColumn f i := by
  letI := pushPreservesZero (componentPointsMap f i)
  exact (HomologicalComplex.singleMapHomologicalComplex (push (componentPointsMap f i))
    (ComplexShape.up ℕ) 0).inv.app _ ≫
  Mumford.ClosedStratumDeRhamResolution.augmentation (E := (P.componentVariety i).analyticModel)
    (componentPointsMap f i)

theorem componentAugmentation_zero {W : Variety} {P : SmoothProjectivePresentation}
    (f : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) :
    (componentAugmentation f i).f 0 =
      (push (componentPointsMap f i)).map
        (LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf
          (P.componentVariety i).analyticModel (P.componentVariety i).analyticSpace) := by
  simp [componentAugmentation, Mumford.ClosedStratumDeRhamResolution.augmentation,
    DeRhamResolution.manifoldLocallyConstantDeRhamAugmentation,
    HomologicalComplex.singleMapHomologicalComplex,HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f]
  apply congrArg ((push (componentPointsMap f i)).map)
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem ambientRestriction_constant {W : Variety} {P : SmoothProjectivePresentation}
    (p : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) :
    LocallyConstantKernel.manifoldLocallyConstantToZeroSheaf W.analyticModel W.analyticSpace ≫
        (ambientRestriction p).f 0 ≫ columnProjection p 0 i =
      locallyConstantDirectImage (componentPointsMap p i) ≫ (componentAugmentation p i).f 0 := by
  have h := congrArg (fun a : ambientDeRham W ⟶ componentColumn p i => a.f 0) (ambientRestriction_π p i)
  change (ambientRestriction p).f 0 ≫ columnProjection p 0 i = (ambientComponentRestriction p i).f 0 at h
  rw [h,componentAugmentation_zero]
  exact Mumford.ManifoldDeRhamClosedAugmentation.augmentation_natural
    (schemeComplexPoints.map (ambientComponentMap p i))
    ((P.componentVariety i).real_contMDiff_map (ambientComponentMap p i) ∞)

theorem componentAugmentation_quasiIso {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (i : irreducibleComponents P.carrier) (h : IsClosedEmbedding (componentPointsMap f i)) :
    QuasiIso (componentAugmentation f i) := by
  let : QuasiIso (Mumford.ClosedStratumDeRhamResolution.augmentation
    (E := (P.componentVariety i).analyticModel) (componentPointsMap f i)) :=
    Mumford.ClosedStratumDeRhamResolution.augmentation_quasiIso (componentPointsMap f i) h
  unfold componentAugmentation
  exact quasiIso_comp _ _

def constantsColumn {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver) :
    FormSheaves (basePoints W) := ∏ᶜ componentConstants f

def columnAugmentation {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver) :
    (CochainComplex.single₀ _).obj (constantsColumn f) ⟶ column f :=
  piComparison (CochainComplex.single₀ _) (componentConstants f) ≫ Limits.Pi.map (componentAugmentation f)

@[reassoc, simp]
theorem columnAugmentation_π {W : Variety} {P : SmoothProjectivePresentation}
    (f : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) :
    columnAugmentation f ≫ Pi.π (componentColumn f) i =
      (CochainComplex.single₀ _).map (Pi.π (componentConstants f) i) ≫ componentAugmentation f i := by
  simp only [columnAugmentation,Category.assoc,Pi.map_π,piComparison_comp_π_assoc]

@[reassoc, simp]
theorem columnAugmentation_zero_π {W : Variety} {P : SmoothProjectivePresentation}
    (f : P.toOver ⟶ W.toOver) (i : irreducibleComponents P.carrier) :
    (columnAugmentation f).f 0 ≫ columnProjection f 0 i =
      Pi.π (componentConstants f) i ≫ (componentAugmentation f i).f 0 :=
  congrArg (fun a : (CochainComplex.single₀ _).obj (constantsColumn f) ⟶ componentColumn f i => a.f 0)
    (columnAugmentation_π f i)

theorem columnAugmentation_pullback_π {W : Variety} {P Q : SmoothProjectivePresentation}
    (f : P.toOver ⟶ Q.toOver) (p : P.toOver ⟶ W.toOver) (q : Q.toOver ⟶ W.toOver)
    (h : f ≫ q = p) (i : irreducibleComponents P.carrier) :
    (columnAugmentation q).f 0 ≫ (columnPullback f p q h).f 0 ≫ columnProjection p 0 i =
      Pi.π (componentConstants q) (imageComponent f i) ≫
        componentConstantPullback f p q h i ≫ (componentAugmentation p i).f 0 := by
  have hp := congrArg (fun a : column q ⟶ componentColumn p i => a.f 0)
    (columnPullback_component f p q h i)
  simp only [HomologicalComplex.comp_f] at hp
  change (columnAugmentation q).f 0 ≫
      ((columnPullback f p q h).f 0 ≫ (Pi.π (componentColumn p) i).f 0) = _
  rw [hp,← Category.assoc]
  have hq := columnAugmentation_zero_π q (imageComponent f i)
  rw [hq,Category.assoc,componentAugmentation_zero,componentAugmentation_zero]
  exact congrArg ((Pi.π (componentConstants q) (imageComponent f i)) ≫ ·)
    (pushedConstantPullbackOver_deRham _ _ _ _ _)

theorem columnAugmentation_quasiIso {W : Variety} {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver)
    (h : ∀ i, IsClosedEmbedding (componentPointsMap f i)) : QuasiIso (columnAugmentation f) := by
  let : AlgebraicGeometry.IsNoetherian P.carrier := P.projective.isNoetherian
  let : Finite (irreducibleComponents P.carrier) := inferInstance
  let : PreservesLimit (Discrete.functor (componentConstants f)) (CochainComplex.single₀ _) :=
    preservesProduct_of_preservesBiproduct _
  let : ∀ i, QuasiIso (componentAugmentation f i) := fun i => componentAugmentation_quasiIso f i (h i)
  let : QuasiIso (Limits.Pi.map (componentAugmentation f)) := quasiIso_piMap _
  unfold columnAugmentation
  exact quasiIso_comp _ _

#print axioms factorPullback
#print axioms factorPullback_comp
#print axioms columnPullback_comp
#print axioms columnPullback_id
#print axioms columnPullback_component
#print axioms quasiIso_piMap
#print axioms componentFormHom_d
#print axioms columnFormHom_pullback
#print axioms columnFormLinear
#print axioms columnAugmentation_quasiIso
#print axioms componentAugmentation_zero

end
end MumfordUpstream.ClosedProjectiveDeRhamColumn
