import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.ModulePushforwardSquare
import OAI.AlgebraicGeometry.Comparison.Betti.AnalytifiedForm

/-! Pullback of the native holomorphic forms over the actual map of
smooth complex schemes, retaining the analytic structure-ring action. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

abbrev preimageOpen := ModulePushforwardSquare.analyticSchemePreimageOpen f

def analyticOpenRestriction (U : Opens (schemeComplexPoints Y)) : preimageOpen f U → U :=
  fun x => ⟨schemeComplexPoints.map f x.val,x.property⟩

theorem analyticOpenRestriction_contMDiff (U : Opens (schemeComplexPoints Y)) :
    ContMDiff 𝓘(ℂ, RegularSmoothness.NativeModel X) 𝓘(ℂ, RegularSmoothness.NativeModel Y) ∞
      (analyticOpenRestriction f U) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map f ∞).comp
    contMDiff_subtype_val

private abbrev F (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf Z q
private abbrev I := ModulePushforwardSquare.analyticHolomorphicModulePushforward f

private def holomorphicExteriorToPushforwardPresheaf (q : ℕ) : (F Y q).val ⟶ ((I f).obj (F X q)).val where
  app U := by
    let pullback := HolomorphicPullback.pullback (analyticOpenRestriction f U.unop)
      (analyticOpenRestriction_contMDiff f U.unop) q
    let R := (StructureMorphism.analyticHolomorphicStructureSheaf Y).obj.obj U
    exact ModuleCat.ofHom (R := R) (X := (F Y q).val.obj U) (Y := ((I f).obj (F X q)).val.obj U) {
      toFun := pullback
      map_add' := pullback.map_add
      map_smul' := ManifoldHolomorphicModules.pullback_function_smul (analyticOpenRestriction f U.unop)
        (analyticOpenRestriction_contMDiff f U.unop) q }
  naturality {U V} k := by
    apply ConcreteCategory.hom_ext
    intro a
    let h := leOfHom k.unop
    let h' : preimageOpen f V.unop ≤ preimageOpen f U.unop := fun _ hx => h hx
    let inc := Opens.inclusion h
    let inc' := Opens.inclusion h'
    let hI := contMDiff_inclusion (I := 𝓘(ℂ, RegularSmoothness.NativeModel Y)) (n := ∞) h
    let hI' := contMDiff_inclusion (I := 𝓘(ℂ, RegularSmoothness.NativeModel X)) (n := ∞) h'
    let hF := analyticOpenRestriction_contMDiff f U.unop
    let hF' := analyticOpenRestriction_contMDiff f V.unop
    change HolomorphicPullback.pullback (analyticOpenRestriction f V.unop) hF' q
        (HolomorphicPullback.pullback inc hI q a) =
      HolomorphicPullback.pullback inc' hI' q (HolomorphicPullback.pullback (analyticOpenRestriction f U.unop) hF q a)
    rw [← HolomorphicPullback.pullback_comp, ← HolomorphicPullback.pullback_comp]
    rfl

/-- Holomorphic differential forms pull back along the underlying
holomorphic map of any smooth complex schemes. -/
def holomorphicExteriorToPushforward (q : ℕ) : F Y q ⟶ (I f).obj (F X q) :=
  ⟨holomorphicExteriorToPushforwardPresheaf f q⟩

theorem holomorphicExteriorToPushforward_apply (U : Opens (schemeComplexPoints Y)) (q : ℕ)
    (a : Holomorphic.DeRhamComplex.forms (RegularSmoothness.NativeModel Y) U q) :
    (holomorphicExteriorToPushforward f q).val.app (op U) a =
      HolomorphicPullback.pullback (analyticOpenRestriction f U)
        (analyticOpenRestriction_contMDiff f U) q a := rfl

#print axioms holomorphicExteriorToPushforward_apply

end
end MumfordUpstream.NativeHolomorphicExteriorPullback
