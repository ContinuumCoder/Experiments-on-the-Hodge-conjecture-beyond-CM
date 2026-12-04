import MumfordUpstream.CurveLeraySupport
import MumfordUpstream.CurveCorrespondenceSupport
import MumfordUpstream.CurveRetraction

/-! The support-transfer argument yields actual curve correspondences
from normalized compact corrections and a degree-five coniveau description.
The coefficient lifts and the supports of the boundary images are explicit
hypotheses on the chosen smooth projective compactification. -/

namespace Mumford.Mumford1969LeraySupportAssembly

open AlgebraicGeometry Mumford.Betti
open Mumford.Coniveau (Support geometricConiveau supportedCohomology)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

/-- The finite-generation form of the degree-five coniveau description
by algebraic correspondences from smooth projective curves. -/
def DegreeFiveCurveGeneration (P : Variety) : Prop :=
  ∃ (r : ℕ) (C : Fin r → Variety) (Z : ∀ i, CurveCorrespondence (C i) P),
    geometricConiveau P 2 5 ≤ (sumForward Z).range

theorem baseChange_range_mono {A B V : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup V] [Module ℚ V]
    (f : A →ₗ[ℚ] V) (g : B →ₗ[ℚ] V) (h : f.range ≤ g.range) :
    (f.baseChange ℂ).range ≤ (g.baseChange ℂ).range := by
  rintro _ ⟨x,rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨y,hy⟩ := h (LinearMap.mem_range_self f x)
    exact ⟨a ⊗ₜ[ℚ] y,by rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,hy]⟩
  | add x y hx hy =>
    rw [map_add]
    exact (g.baseChange ℂ).range.add_mem hx hy

/-- The algebraic curve correction uses its actual forward cycle action.
The remaining divisor corrections and deleted fibers are tested against
finite algebraic supports on the target of the trace. -/
structure CompactCorrections {G P : Variety}
    (trace : G.rationalCohomology 5 →ₗ[ℚ] P.rationalCohomology 5)
    (odd : Submodule ℚ (G.rationalCohomology 5)) where
  Fiber : Type
  [fiberAdd : AddCommGroup Fiber]
  [fiberModule : Module ℚ Fiber]
  Leray : Type
  [lerayAdd : AddCommGroup Leray]
  [lerayModule : Module ℚ Leray]
  Tate : Type
  [tateAdd : AddCommGroup Tate]
  [tateModule : Module ℚ Tate]
  fiber : odd →ₗ[ℚ] Fiber
  restrict : fiber.ker →ₗ[ℚ] Leray
  tate : Leray →ₗ[ℚ] Tate
  invariant : Submodule ℚ odd
  liftFiber : fiber.range ≤ invariant.map fiber
  invariantSupport : ∀ x ∈ invariant, (x : G.rationalCohomology 5) ∈ geometricConiveau G 2 5
  curveCount : ℕ
  curveSource : Fin curveCount → Variety
  curve : ∀ i, CurveCorrespondence (curveSource i) G
  curveProper : ∀ i, IsProper (curve i).second.left
  curveInKernel : ∀ i, (curveSource i).rationalCohomology 1 →ₗ[ℚ] fiber.ker
  curveAction : ∀ i u, ((curveInKernel i u : odd) : G.rationalCohomology 5) = (curve i).forward u
  liftTate : (tate.comp restrict).range ≤ (⨆ i, (curveInKernel i).range).map (tate.comp restrict)
  divisorCount : ℕ
  divisorSource : Fin divisorCount → Variety
  divisorDimension : ∀ i, 3 + 5 = 2 * (divisorSource i).complexDimension
  graphDimension : 5 + 5 = 2 * G.complexDimension
  divisorInclusion : ∀ i, (divisorSource i).toOver ⟶ G.toOver
  divisorInKernel : ∀ i, (divisorSource i).rationalCohomology 3 →ₗ[ℚ] fiber.ker
  divisorAction : ∀ i u, ((divisorInKernel i u : odd) : G.rationalCohomology 5) =
    pushforward (divisorInclusion i) 3 5 5 (divisorDimension i) graphDimension u
  liftDivisor : tate.ker ⊓ restrict.range ≤ (⨆ i, (divisorInKernel i).range).map restrict
  divisorSupport : Fin divisorCount → Support P 2
  divisorSupported : ∀ i u,
    trace (pushforward (divisorInclusion i) 3 5 5 (divisorDimension i) graphDimension u) ∈
      supportedCohomology P (divisorSupport i).points 5
  boundarySupport : Support P 2
  boundarySupported : ∀ x ∈ restrict.ker,
    trace ((x : odd) : G.rationalCohomology 5) ∈ supportedCohomology P boundarySupport.points 5
  tracePreservesConiveau : geometricConiveau G 2 5 ≤ (geometricConiveau P 2 5).comap trace

attribute [instance] CompactCorrections.fiberAdd CompactCorrections.fiberModule
  CompactCorrections.lerayAdd CompactCorrections.lerayModule
  CompactCorrections.tateAdd CompactCorrections.tateModule

theorem trace_odd_le_geometricConiveau {G P : Variety}
    {trace : G.rationalCohomology 5 →ₗ[ℚ] P.rationalCohomology 5}
    {odd : Submodule ℚ (G.rationalCohomology 5)} (A : CompactCorrections trace odd) :
    odd.map trace ≤ geometricConiveau P 2 5 := by
  let use := trace.comp (odd.subtype.comp A.fiber.ker.subtype)
  have hCurve : (⨆ i, (A.curveInKernel i).range) ≤ (geometricConiveau P 2 5).comap use := by
    apply iSup_le
    intro i
    rintro x ⟨u,rfl⟩
    change trace ((A.curveInKernel i u : odd) : G.rationalCohomology 5) ∈ geometricConiveau P 2 5
    rw [A.curveAction]
    exact A.tracePreservesConiveau ((A.curve i).forward_mem_coniveau_two (A.curveProper i) u)
  have hDivisor : (⨆ i, (A.divisorInKernel i).range) ≤ (geometricConiveau P 2 5).comap use := by
    apply iSup_le
    intro i
    rintro x ⟨u,rfl⟩
    change trace ((A.divisorInKernel i u : odd) : G.rationalCohomology 5) ∈ geometricConiveau P 2 5
    rw [A.divisorAction]
    exact (le_iSup (fun S : Support P 2 => supportedCohomology P S.points 5) (A.divisorSupport i))
      (A.divisorSupported i u)
  exact coniveau_of_curve_leray_corrections trace odd A.fiber A.invariant A.liftFiber A.restrict A.tate
    (⨆ i, (A.curveInKernel i).range) (⨆ i, (A.divisorInKernel i).range) A.liftTate A.liftDivisor
    (fun x hx => A.tracePreservesConiveau (A.invariantSupport x hx))
    (fun _ hx => hCurve hx) (fun _ hx => hDivisor hx)
    (fun x hx => (le_iSup (fun S : Support P 2 => supportedCohomology P S.points 5) A.boundarySupport)
      (A.boundarySupported x hx))

/-- A single finite family of actual algebraic curves supplies every
complexified word in the image of the normalized odd trace. -/
theorem exists_curve_range_of_compactCorrections {G P : Variety}
    {trace : G.rationalCohomology 5 →ₗ[ℚ] P.rationalCohomology 5}
    {odd : Submodule ℚ (G.rationalCohomology 5)} (A : CompactCorrections trace odd)
    (hVial : DegreeFiveCurveGeneration P) {J : Type}
    (word : J → ℂ ⊗[ℚ] P.rationalCohomology 5)
    (hWord : ∀ i, word i ∈ ((trace.comp odd.subtype).baseChange ℂ).range) :
    ∃ (r : ℕ) (C : Fin r → Variety) (Z : ∀ i, CurveCorrespondence (C i) P),
      ∀ i, word i ∈ ((sumForward Z).baseChange ℂ).range := by
  obtain ⟨r,C,Z,hZ⟩ := hVial
  have h : (trace.comp odd.subtype).range ≤ geometricConiveau P 2 5 := by
    rintro _ ⟨x,rfl⟩
    exact trace_odd_le_geometricConiveau A ⟨x.val,x.property,rfl⟩
  refine ⟨r,C,Z,?_⟩
  intro i
  exact baseChange_range_mono (trace.comp odd.subtype) (sumForward Z) (h.trans hZ) (hWord i)

#print axioms trace_odd_le_geometricConiveau
#print axioms exists_curve_range_of_compactCorrections

end
end Mumford.Mumford1969LeraySupportAssembly
