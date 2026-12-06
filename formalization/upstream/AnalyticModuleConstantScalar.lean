import MumfordUpstream.NativeHolomorphicExteriorPullback
import MumfordUpstream.ComplexCochainScalar

/-! Constant complex scalars act directly on every analytified module,
and commute with the pushforward along a map of smooth complex models. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.NativeHolomorphicExteriorPullback MumfordUpstream.ComplexCochainScalar
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000

private abbrev T (X : Over complexBase) := schemeComplexPoints X
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev R (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev G (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := SheafOfModules.toSheaf.{0} (R X)

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

local instance analyticConstantCoefficientCommRing (U : (Opens (T X))ᵒᵖ) : CommRing ((R X).obj.obj U) :=
  inferInstanceAs (CommRing C^∞⟮𝓘(ℂ,E X), U.unop; 𝓘(ℂ), ℂ⟯)

def analyticConstantFunction (U : Opens (T X)) (a : ℂ) : (R X).obj.obj (op U) :=
  (show C^∞⟮𝓘(ℂ,E X), U; 𝓘(ℂ), ℂ⟯ from ⟨fun _ => a,contMDiff_const⟩)

private theorem analyticConstantFunction_restrict {U V : Opens (T X)} (f : U ⟶ V) (a : ℂ) :
    (R X).obj.map f.op (analyticConstantFunction X V a) = analyticConstantFunction X U a := by
  rfl

private def scalarLinear {R : Type*} [CommRing R] (M : ModuleCat R) (a : R) : M ⟶ M :=
  ModuleCat.ofHom {
    toFun := fun x => a • x
    map_add' := fun x y => smul_add a x y
    map_smul' := fun s x => by change a • s • x = s • a • x; rw [smul_smul,smul_smul,mul_comm]
  }

private theorem scalarLinear_apply {R : Type*} [CommRing R] (M : ModuleCat R) (a : R) (x : M) :
    scalarLinear M a x = a • x := rfl

private theorem scalarLinear_restrict_apply {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : ModuleCat S) (a : S) (x : (ModuleCat.restrictScalars f).obj M) :
    (ModuleCat.restrictScalars f).map (scalarLinear M a) x = a • (show M from x) := rfl

def analyticModuleConstantScalar (M : SheafOfModules (R X)) (a : ℂ) : M ⟶ M where
  val := {
    app := fun U => scalarLinear (M.val.obj U) (analyticConstantFunction X U.unop a)
    naturality := by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro x
      have h := (M.val.map f).hom.map_smul (analyticConstantFunction X U.unop a) x
      simp only [ConcreteCategory.comp_apply, scalarLinear_apply, scalarLinear_restrict_apply]
      change analyticConstantFunction X V.unop a • M.val.map f x =
        M.val.map f (analyticConstantFunction X U.unop a • x)
      let z : M.val.obj V := M.val.map f x
      change M.val.map f (analyticConstantFunction X U.unop a • x) =
        (R X).obj.map f (analyticConstantFunction X U.unop a) • z at h
      exact (h.trans (congrArg (fun s : (R X).obj.obj V => s • z)
        (analyticConstantFunction_restrict X f.unop a))).symm
  }

theorem analyticModuleConstantScalar_apply (M : SheafOfModules (R X)) (a : ℂ)
    (U : Opens (T X)) (x : M.val.obj (op U)) :
    (analyticModuleConstantScalar X M a).val.app (op U) x = analyticConstantFunction X U a • x := by
  exact scalarLinear_apply (M.val.obj (op U)) (analyticConstantFunction X U a) x

theorem analyticModuleConstantScalar_naturality {M N : SheafOfModules (R X)}
    (f : M ⟶ N) (a : ℂ) :
    analyticModuleConstantScalar X M a ≫ f = f ≫ analyticModuleConstantScalar X N a := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  change f.val.app U ((analyticModuleConstantScalar X M a).val.app U x) =
    (analyticModuleConstantScalar X N a).val.app U (f.val.app U x)
  have h₀ := analyticModuleConstantScalar_apply X M a U.unop x
  have h₁ := analyticModuleConstantScalar_apply X N a U.unop (f.val.app U x)
  let m := f.val.app U
  exact (congrArg (fun y => m y) h₀).trans (((m.hom).map_smul _ x).trans h₁.symm)

variable {X} {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

private abbrev P := ModulePushforwardSquare.analyticHolomorphicModulePushforward f

theorem analyticConstantFunction_pullback (U : Opens (T Y)) (a : ℂ) :
    (ModulePushforwardSquare.analyticHolomorphicStructurePullback f).hom.app (op U)
      (analyticConstantFunction Y U a) = analyticConstantFunction X (preimageOpen f U) a := by
  apply ContMDiffMap.ext
  intro x
  rfl

theorem analyticModuleConstantScalar_pushforward (M : SheafOfModules (R X)) (a : ℂ) :
    analyticModuleConstantScalar Y ((P f).obj M) a = (P f).map (analyticModuleConstantScalar X M a) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  let z : M.val.obj (op (preimageOpen f U.unop)) := x
  let c := (ModulePushforwardSquare.analyticHolomorphicStructurePullback f).hom.app U
      (analyticConstantFunction Y U.unop a)
  let c' := analyticConstantFunction X (preimageOpen f U.unop) a
  have h₀ : (analyticModuleConstantScalar Y ((P f).obj M) a).val.app U x = c • z :=
    analyticModuleConstantScalar_apply Y ((P f).obj M) a U.unop x
  have h₁ : ((P f).map (analyticModuleConstantScalar X M a)).val.app U x = c' • z :=
    analyticModuleConstantScalar_apply X M a (preimageOpen f U.unop) z
  exact h₀.trans ((congrArg (· • z) (analyticConstantFunction_pullback f U.unop a)).trans h₁.symm)

#print axioms analyticModuleConstantScalar_naturality
#print axioms analyticModuleConstantScalar_pushforward

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
