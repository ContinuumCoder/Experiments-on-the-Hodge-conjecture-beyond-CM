import MumfordUpstream.CubicHolomorphicPoles
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.Presheaf
import Mathlib.Topology.Sheaves.Abelian

/-! # The pole-order sheaf on an affine chart -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def restrictToAffineComplement (a : AmbientChartIndex) : Opens AmbientModel ⥤ Opens AmbientModel where
  obj V := V ⊓ affineComplement a
  map h := homOfLE (inf_le_inf_right _ (leOfHom h))

abbrev modelHolomorphicFormsPresheaf (p : ℕ) : (Opens AmbientModel)ᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  (Holomorphic.Presheaf.presheafComplex AmbientModel AmbientModel).X p

def affineComplementFormsPresheaf (a : AmbientChartIndex) (p : ℕ) :
    (Opens AmbientModel)ᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  (restrictToAffineComplement a).op ⋙ modelHolomorphicFormsPresheaf p

def reciprocalOnIntersection (a : AmbientChartIndex) (V : Opens AmbientModel) :
    C^∞⟮𝓘(ℂ, AmbientModel), ↥(V ⊓ affineComplement a); 𝓘(ℂ), ℂ⟯ :=
  (affineEquationReciprocal a).comp
    ⟨Opens.inclusion inf_le_right, contMDiff_inclusion inf_le_right⟩

/-- Divide an actual holomorphic form on an open set in the model by the
indicated power of the equation, on the intersection with the complement. -/
def affinePoleOnOpen (a : AmbientChartIndex) (p k : ℕ) (V : Opens AmbientModel) :
    Holomorphic.DeRhamComplex.forms AmbientModel V p →ₗ[ℂ]
      Holomorphic.DeRhamComplex.forms AmbientModel (↥(V ⊓ affineComplement a)) p :=
  (Holomorphic.FunctionMultiplication.multiplyByHolomorphicFunction (reciprocalOnIntersection a V ^ k) p).comp
    (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion inf_le_left) (contMDiff_inclusion inf_le_left) p)

theorem affinePoleOnOpen_natural (a : AmbientChartIndex) (p k : ℕ)
    {V W : Opens AmbientModel} (h : V ≤ W) (η : Holomorphic.DeRhamComplex.forms AmbientModel W p) :
    Holomorphic.HolomorphicPullback.pullback (Opens.inclusion (inf_le_inf_right (affineComplement a) h))
      (contMDiff_inclusion (inf_le_inf_right (affineComplement a) h)) p (affinePoleOnOpen a p k W η) =
    affinePoleOnOpen a p k V (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h)
      (contMDiff_inclusion h) p η) := by
  let j := (Opens.inclusion (inf_le_inf_right (affineComplement a) h) :
    (↥(V ⊓ affineComplement a)) → ↥(W ⊓ affineComplement a))
  let hj : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞ j := contMDiff_inclusion _
  change Holomorphic.HolomorphicPullback.pullback j hj p
      ((reciprocalOnIntersection a W ^ k) • Holomorphic.HolomorphicPullback.pullback
        (Opens.inclusion inf_le_left) (contMDiff_inclusion inf_le_left) p η) = _
  rw [ManifoldHolomorphicModules.pullback_function_smul]
  have he : (reciprocalOnIntersection a W ^ k).comp ⟨j, hj⟩ = reciprocalOnIntersection a V ^ k := by
    apply ContMDiffMap.ext
    intro x
    rfl
  change _ = reciprocalOnIntersection a V ^ k • Holomorphic.HolomorphicPullback.pullback
      (Opens.inclusion inf_le_left) (contMDiff_inclusion inf_le_left) p
      (Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h) (contMDiff_inclusion h) p η)
  rw [he, ← Holomorphic.HolomorphicPullback.pullback_comp, ← Holomorphic.HolomorphicPullback.pullback_comp]
  rfl

/-- The maps of numerators on opens form a morphism of native presheaves. -/
def affinePolePresheafMap (a : AmbientChartIndex) (p k : ℕ) :
    modelHolomorphicFormsPresheaf p ⟶ affineComplementFormsPresheaf a p where
  app V := ModuleCat.ofHom (affinePoleOnOpen a p k V.unop)
  naturality V W h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    exact (affinePoleOnOpen_natural a p k (leOfHom h.unop) η).symm

abbrev affinePoleSheafification :=
  presheafToSheaf (Opens.grothendieckTopology AmbientModel) (ModuleCat.{0} ℂ)

/-- The native sheaf of chart forms that acquire a holomorphic numerator
after multiplying by the specified power of the local equation. -/
def affinePoleOrderSheaf (a : AmbientChartIndex) (p k : ℕ) :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of AmbientModel) := by
  let F := affinePoleSheafification
  let f : F.obj (modelHolomorphicFormsPresheaf p) ⟶ F.obj (affineComplementFormsPresheaf a p) :=
    F.map (affinePolePresheafMap a p k)
  haveI : HasImages (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of AmbientModel)) := inferInstance
  exact image f

def vanishingFormsOnOpen (p : ℕ) (S : Set AmbientModel) (V : Opens AmbientModel) :
    Submodule ℂ (Holomorphic.DeRhamComplex.forms AmbientModel V p) where
  carrier := {η | ∀ x : V, x.val ∈ S → Holomorphic.DeRhamComplex.inclusion AmbientModel V p η x = 0}
  zero_mem' x _ := by simp
  add_mem' hη hξ x hx := by
    simp only [map_add]
    change Holomorphic.DeRhamComplex.inclusion AmbientModel V p _ x +
      Holomorphic.DeRhamComplex.inclusion AmbientModel V p _ x = 0
    rw [hη x hx, hξ x hx, add_zero]
  smul_mem' c _ hη x hx := by
    simp only [map_smul]
    change c • Holomorphic.DeRhamComplex.inclusion AmbientModel V p _ x = 0
    rw [hη x hx]
    exact _root_.smul_zero (A := OAI.Analysis.DifferentialForms.Manifold.Basic.FormValue AmbientModel p) c

theorem vanishingFormsOnOpen_restrict (p : ℕ) (S : Set AmbientModel) {U V : Opens AmbientModel} (h : U ≤ V)
    (η : vanishingFormsOnOpen p S V) :
    Holomorphic.HolomorphicPullback.pullback (Opens.inclusion h) (contMDiff_inclusion h) p η.val ∈
      vanishingFormsOnOpen p S U := by
  intro x hx
  have hz : Holomorphic.DeRhamComplex.inclusion AmbientModel V p η.val (Opens.inclusion h x) = 0 :=
    η.property (Opens.inclusion h x) hx
  rw [Holomorphic.HolomorphicPullback.pullback_inclusion,
    OAI.Analysis.DifferentialForms.Manifold.Algebra.SmoothManifoldForm.pullback_apply, hz]
  rfl

def vanishingFormsPresheaf (p : ℕ) (S : Set AmbientModel) : (Opens AmbientModel)ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj V := ModuleCat.of ℂ (vanishingFormsOnOpen p S V.unop)
  map {V W} h := ModuleCat.ofHom (((modelHolomorphicFormsPresheaf p).map h).hom.comp
    (vanishingFormsOnOpen p S V.unop).subtype |>.codRestrict (vanishingFormsOnOpen p S W.unop)
      (vanishingFormsOnOpen_restrict p S (leOfHom h.unop)))
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun g => g x.val) ((modelHolomorphicFormsPresheaf p).map_id V)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun t => t x.val) ((modelHolomorphicFormsPresheaf p).map_comp f g)

def vanishingFormsInclusion (p : ℕ) (S : Set AmbientModel) :
    vanishingFormsPresheaf p S ⟶ modelHolomorphicFormsPresheaf p where
  app V := ModuleCat.ofHom (vanishingFormsOnOpen p S V.unop).subtype
  naturality _ _ _ := rfl

/-- The chart sheaf of double poles whose cleared top forms vanish at the supplied points. -/
def affineDoublePoleOrderSheaf (a : AmbientChartIndex) (S : Set AmbientModel) :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of AmbientModel) := by
  let F := affinePoleSheafification
  let f : F.obj (vanishingFormsPresheaf 5 S) ⟶ F.obj (affineComplementFormsPresheaf a 5) :=
    F.map (vanishingFormsInclusion 5 S ≫ affinePolePresheafMap a 5 2)
  haveI : HasImages (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of AmbientModel)) := inferInstance
  exact image f

#print axioms affinePolePresheafMap
#print axioms affinePoleOrderSheaf
#print axioms affineDoublePoleOrderSheaf

end

end MumfordUpstream.CubicAmbientTopology
