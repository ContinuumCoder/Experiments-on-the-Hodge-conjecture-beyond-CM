import MumfordUpstream.HolomorphicModuleChartReadout

/-! Point evaluation of actual holomorphic forms after a module direct image. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  RegularSmoothness.NativeModel Z
private abbrev T := schemeComplexPoints
private abbrev P := ModulePushforwardSquare.analyticHolomorphicModulePushforward f
private abbrev R (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf Z
private abbrev O (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] (n : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf Z n
private abbrev Hol (V : Opens (T Y)) := C^∞⟮𝓘(ℂ,E Y), V; 𝓘(ℂ), ℂ⟯
private abbrev S (M : SheafOfModules (R Y)) (V : Opens (T Y)) := M.val.obj (op V)

variable {M : SheafOfModules (R Y)} {n : ℕ} (η : M ⟶ (P f).obj (O X n))
variable (Q : OpenPartialHomeomorph (T X) F)
  (hQ : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E X) ∞ Q.symm Q.target)

/-- Take the normal form in a chart on the domain of the pushforward. -/
def holomorphicPushforwardChartReadout (V : Opens (T Y)) (x : T X)
    (hx : schemeComplexPoints.map f x ∈ V) (hS : x ∈ Q.source) (v : Fin n → F) : S M V →+ ℂ :=
  (holomorphicChartPointReadout Q hQ (preimageOpen f V) n x hx hS v).comp
    ((η.val.app (op V)).hom.toAddMonoidHom)

theorem holomorphicPushforwardChartReadout_smul (V : Opens (T Y)) (x : T X)
    (hx : schemeComplexPoints.map f x ∈ V) (hS : x ∈ Q.source) (v : Fin n → F)
    (g : Hol V) (a : S M V) :
    holomorphicPushforwardChartReadout f η Q hQ V x hx hS v (g • a) =
      g ⟨schemeComplexPoints.map f x,hx⟩ * holomorphicPushforwardChartReadout f η Q hQ V x hx hS v a := by
  let p := (η.val.app (op V)).hom
  let b := holomorphicChartPointReadout Q hQ (preimageOpen f V) n x hx hS v
  let s : DeRhamComplex.forms (E X) (preimageOpen f V) n := p a
  let g' : C^∞⟮𝓘(ℂ,E X), preimageOpen f V; 𝓘(ℂ), ℂ⟯ :=
    (ModulePushforwardSquare.analyticHolomorphicStructurePullback f).hom.app (op V) g
  change b (p (g • a)) = g ⟨schemeComplexPoints.map f x,hx⟩ * b (p a)
  have hp : (show DeRhamComplex.forms (E X) (preimageOpen f V) n from p (g • a)) = g' • s := p.map_smul g a
  have hg : g' ⟨x,hx⟩ = g ⟨schemeComplexPoints.map f x,hx⟩ :=
    ModulePushforwardSquare.analyticHolomorphicStructurePullback_apply f V g ⟨x,hx⟩
  exact (congrArg b hp).trans
    ((holomorphicChartPointReadout_smul Q hQ (preimageOpen f V) n x hx hS v g' s).trans
      (congrArg (· * b s) hg))

variable [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]

theorem holomorphicPushforwardChartReadout_restrict {U V : Opens (T Y)} (k : U ≤ V)
    (x : T X) (hx : schemeComplexPoints.map f x ∈ U) (hS : x ∈ Q.source) (v : Fin n → F)
    (a : S M V) :
    holomorphicPushforwardChartReadout f η Q hQ U x hx hS v (M.val.map (homOfLE k).op a) =
      holomorphicPushforwardChartReadout f η Q hQ V x (k hx) hS v a := by
  let k' : preimageOpen f U ≤ preimageOpen f V := fun _ hy => k hy
  let p := (η.val.app (op V)).hom
  let q := (η.val.app (op U)).hom
  let b := holomorphicChartPointReadout Q hQ (preimageOpen f U) n x hx hS v
  let c := holomorphicChartPointReadout Q hQ (preimageOpen f V) n x (k hx) hS v
  have h := DFunLike.congr_fun (congrArg (fun m => m.hom) (η.val.naturality (homOfLE k).op)) a
  change q (M.val.map (homOfLE k).op a) = (O X n).val.map (homOfLE k').op (p a) at h
  change b (q (M.val.map (homOfLE k).op a)) = c (p a)
  rw [h]
  exact holomorphicChartPointReadout_restrict Q hQ k' n x hx hS v (p a)

#print axioms holomorphicPushforwardChartReadout_smul
#print axioms holomorphicPushforwardChartReadout_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
