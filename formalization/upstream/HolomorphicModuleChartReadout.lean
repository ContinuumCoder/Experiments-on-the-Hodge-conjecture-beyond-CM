import MumfordUpstream.HolomorphicChartPointReadout
import MumfordUpstream.NativeHolomorphicExteriorPullback

/-! Point evaluation after a morphism of holomorphic modules. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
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
variable {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom]

private abbrev E := RegularSmoothness.NativeModel X
private abbrev T := schemeComplexPoints X
private abbrev R := StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev O (n : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X n
private abbrev Hol (V : Opens (T (X := X))) :=
  C^∞⟮𝓘(ℂ,E (X := X)), V; 𝓘(ℂ), ℂ⟯
private abbrev S (M : SheafOfModules (R (X := X))) (V : Opens (T (X := X))) :=
  M.val.obj (op V)

variable {M : SheafOfModules (R (X := X))} {n : ℕ} (η : M ⟶ O (X := X) n)
variable (Q : OpenPartialHomeomorph (T (X := X)) F)
  (hQ : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E (X := X)) ∞ Q.symm Q.target)

/-- Read a holomorphic-module section through its form on a chart. -/
def holomorphicModuleChartReadout (V : Opens (T (X := X))) (x : T (X := X)) (hx : x ∈ V)
    (hS : x ∈ Q.source) (v : Fin n → F) : S M V →+ ℂ :=
  (holomorphicChartPointReadout Q hQ V n x hx hS v).comp ((η.val.app (op V)).hom.toAddMonoidHom)

theorem holomorphicModuleChartReadout_smul (V : Opens (T (X := X))) (x : T (X := X)) (hx : x ∈ V)
    (hS : x ∈ Q.source) (v : Fin n → F) (g : Hol V) (a : S M V) :
    holomorphicModuleChartReadout η Q hQ V x hx hS v (g • a) =
      g ⟨x,hx⟩ * holomorphicModuleChartReadout η Q hQ V x hx hS v a := by
  let p := (η.val.app (op V)).hom
  let q := holomorphicChartPointReadout Q hQ V n x hx hS v
  change q (p (g • a)) = g ⟨x,hx⟩ * q (p a)
  exact (congrArg q (p.map_smul g a)).trans
    (holomorphicChartPointReadout_smul Q hQ V n x hx hS v g (p a))

variable [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]

theorem holomorphicModuleChartReadout_restrict {U V : Opens (T (X := X))} (k : U ≤ V)
    (x : T (X := X)) (hx : x ∈ U) (hS : x ∈ Q.source) (v : Fin n → F) (a : S M V) :
    holomorphicModuleChartReadout η Q hQ U x hx hS v (M.val.map (homOfLE k).op a) =
      holomorphicModuleChartReadout η Q hQ V x (k hx) hS v a := by
  let p := (η.val.app (op V)).hom
  let q := (η.val.app (op U)).hom
  let b := holomorphicChartPointReadout Q hQ U n x hx hS v
  let c := holomorphicChartPointReadout Q hQ V n x (k hx) hS v
  have h := DFunLike.congr_fun (congrArg (fun m => m.hom) (η.val.naturality (homOfLE k).op)) a
  change q (M.val.map (homOfLE k).op a) = (O (X := X) n).val.map (homOfLE k).op (p a) at h
  change b (q (M.val.map (homOfLE k).op a)) = c (p a)
  rw [h]
  exact holomorphicChartPointReadout_restrict Q hQ k n x hx hS v (p a)

#print axioms holomorphicModuleChartReadout_smul
#print axioms holomorphicModuleChartReadout_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
