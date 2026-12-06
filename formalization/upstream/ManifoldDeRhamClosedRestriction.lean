import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution
import OAI.Analysis.DifferentialForms.Manifold.LocalPullback
import OAI.Analysis.DifferentialForms.Manifold.PullbackLaws
import OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback

/-! The pullback of actual manifold forms defines a map to the direct
image of the de Rham sheaf complex. It agrees with the ordinary global
smooth pullback. -/

namespace Mumford.ManifoldDeRhamClosedRestriction

open OAI CategoryTheory TopologicalSpace Topology Opposite
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Open
open OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
open scoped _root_.Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

variable (g : M → N) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g)

private def continuousMap : TopCat.of M ⟶ TopCat.of N :=
  TopCat.ofHom ⟨g,hg.continuous⟩

private abbrev preimage (U : Opens N) : Opens M :=
  (Opens.map (continuousMap g hg)).obj U

local instance : (sheafDirectImage (continuousMap g hg)).Additive :=
  sheafDirectImageAdditive (continuousMap g hg)

/-- Pull back the literal tangent covectors on an open subdomain. -/
def openPullback (U : Opens N) (n : ℕ) :
    SmoothOpenManifoldForm F U n →ₗ[ℂ] SmoothOpenManifoldForm E (preimage g hg U) n where
  toFun f := SmoothOpenManifoldForm.ofRaw (preimage g hg U) (f.extension.pullback g)
    (f.extension.pullback_smooth_on (preimage g hg U).isOpen U.isOpen f.smooth
      g hg.contMDiffOn (fun _ hx => hx))
  map_add' f h := by
    apply SmoothOpenManifoldForm.ext
    intro x
    change (f + h).extension.pullback g x = f.extension.pullback g x + h.extension.pullback g x
    rw [SmoothOpenManifoldForm.extension_add]
    ext v
    rfl
  map_smul' c f := by
    apply SmoothOpenManifoldForm.ext
    intro x
    change (c • f).extension.pullback g x = c • f.extension.pullback g x
    rw [SmoothOpenManifoldForm.extension_smul]
    ext v
    rfl

@[simp] theorem openPullback_apply (U : Opens N) (n : ℕ)
    (f : SmoothOpenManifoldForm F U n) (x : preimage g hg U) :
    openPullback g hg U n f x =
      (f ⟨g x.val,x.property⟩).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x.val) := by
  change f.extension.pullback g x = _
  rw [RawManifoldForm.pullback_apply, f.extension_apply ⟨g x.val,x.property⟩]

theorem openPullback_restrict {U V : Opens N} (h : V ≤ U) (n : ℕ)
    (f : SmoothOpenManifoldForm F U n) :
    openPullback g hg V n (SmoothOpenManifoldForm.restrict h f) =
      SmoothOpenManifoldForm.restrict (U := preimage g hg U) (V := preimage g hg V)
        (fun _ hy => h hy) (openPullback g hg U n f) := by
  apply SmoothOpenManifoldForm.ext
  intro x
  simp only [SmoothOpenManifoldForm.restrict_apply, openPullback_apply]

theorem openPullback_onOpen (U : Opens N) (n : ℕ) (f : SmoothManifoldForm F N n) :
    openPullback g hg U n (f.onOpen U) =
      (SmoothManifoldForm.pullback g hg f).onOpen (preimage g hg U) := by
  apply SmoothOpenManifoldForm.ext
  intro x
  simp only [openPullback_apply, SmoothManifoldForm.onOpen_apply, SmoothManifoldForm.pullback_apply]

theorem openPullback_comp {G L : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L] [ChartedSpace G L]
    [IsManifold 𝓘(ℝ, G) ∞ L]
    (k : L → M) (hk : ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, E) ∞ k)
    (U : Opens N) (n : ℕ) (f : SmoothOpenManifoldForm F U n) :
    openPullback (g ∘ k) (hg.comp hk) U n f =
      openPullback k hk (preimage g hg U) n (openPullback g hg U n f) := by
  apply SmoothOpenManifoldForm.ext
  intro x
  have he := congrFun (f.extension.pullback_comp k (hk.mdifferentiable (by simp)) g
    (hg.mdifferentiable (by simp))) x.val
  have hx : g (k x.val) ∈ U := x.property
  simp only [RawManifoldForm.pullback_apply, Function.comp_apply,
    f.extension_apply ⟨g (k x.val),hx⟩] at he
  simpa only [openPullback_apply, Function.comp_apply] using he

theorem d_openPullback (U : Opens N) (n : ℕ) (f : SmoothOpenManifoldForm F U n) :
    SmoothOpenManifoldForm.d (openPullback g hg U n f) =
      openPullback g hg U (n + 1) (SmoothOpenManifoldForm.d f) := by
  apply SmoothOpenManifoldForm.ext
  intro x
  dsimp only [openPullback, LinearMap.coe_mk, AddHom.coe_mk]
  change SmoothOpenManifoldForm.d (SmoothOpenManifoldForm.ofRaw _ _ _) x =
    (SmoothOpenManifoldForm.d f).extension.pullback g x
  rw [SmoothOpenManifoldForm.d_ofRaw_apply,
    f.extension.exteriorDerivative_pullback_on
      (preimage g hg U).isOpen U.isOpen f.smooth g hg.contMDiffOn (fun _ hx => hx) x.property]
  rw [RawManifoldForm.pullback_apply, RawManifoldForm.pullback_apply,
    (SmoothOpenManifoldForm.d f).extension_apply ⟨g x.val,x.property⟩]
  rfl

/-- The literal section maps are natural in the open subdomain. -/
def formPresheafDirectImage (n : ℕ) :
    ManifoldSheaf.manifoldFormPresheaf F N n ⟶
      (TopCat.Presheaf.pushforward (ModuleCat ℂ) (continuousMap g hg)).obj
        (ManifoldSheaf.manifoldFormPresheaf E M n) where
  app U := ModuleCat.ofHom (openPullback g hg U.unop n)
  naturality {_ _} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact openPullback_restrict g hg i.unop.le n f

/-- The actual smooth pullback as a degreewise sheaf morphism. -/
def formSheafDirectImage (n : ℕ) :
    ManifoldSheaf.manifoldFormSheaf F N n ⟶
      (sheafDirectImage (continuousMap g hg)).obj (ManifoldSheaf.manifoldFormSheaf E M n) :=
  ⟨formPresheafDirectImage g hg n⟩

/-- Pullback of the smooth de Rham complex into its actual direct image. -/
def deRhamSheafDirectImage :
    SheafDeRham.manifoldDeRhamSheafComplex F N ⟶
      ((sheafDirectImage (continuousMap g hg)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (SheafDeRham.manifoldDeRhamSheafComplex E M) where
  f := formSheafDirectImage g hg
  comm' n m h := by
    change n + 1 = m at h
    subst m
    simp only [Functor.mapHomologicalComplex_obj_d, SheafDeRham.manifoldDeRhamSheafComplex_d]
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact d_openPullback g hg U.unop n f

#print axioms deRhamSheafDirectImage

end
end Mumford.ManifoldDeRhamClosedRestriction
