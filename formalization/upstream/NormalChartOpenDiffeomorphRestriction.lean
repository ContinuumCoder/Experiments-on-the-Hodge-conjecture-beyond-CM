import MumfordUpstream.HolomorphicOpenDiffeomorphPointReadout
import MumfordUpstream.NativePrincipalDivisorChartForms

/-! Restricting an adapted normal chart to any smaller analytic open
restricts its horizontal divisor coordinates to the literal preimage. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open TopologicalSpace Topology Set
open MumfordUpstream.LogarithmicMeridian
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {E E' N M X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedSpace ℂ E'] [IsScalarTower ℝ ℂ E']
  [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace X] [ChartedSpace E' X] [IsManifold 𝓘(ℂ,E') ∞ X]
  (i : X → M) (hi : Continuous i) (U : Opens M) (V : Opens (N × ℂ))

private abbrev P (B : Opens M) : Opens X := ⟨i ⁻¹' (B : Set M),B.isOpen.preimage hi⟩
private abbrev inc (y : P i hi U) : U := ⟨i y.val,y.property⟩

variable (e : Diffeomorph 𝓘(ℂ,E) 𝓘(ℂ,N × ℂ) U V ∞)
  (d : Diffeomorph 𝓘(ℂ,E') 𝓘(ℂ,N) (P i hi U) (normalZeroOpen V) ∞)
  (h : ∀ y : P i hi U, (e (inc i hi U y)).val = ((d y).val,0))

include h in
theorem normalZeroOpen_openDiffeomorphImage (B : Opens M) :
    normalZeroOpen (openDiffeomorphImage e B) = openDiffeomorphImage d (P i hi B) := by
  ext x
  constructor
  · intro hx
    change (x,(0 : ℂ)) ∈ openDiffeomorphImage e B at hx
    obtain ⟨z,hz,hz'⟩ := hx
    have hxV : (x,(0 : ℂ)) ∈ V := hz' ▸ z.property
    let p : normalZeroOpen V := ⟨x,hxV⟩
    let y := d.symm p
    have hEq : e (inc i hi U y) = z := by
      apply Subtype.ext
      exact (h y).trans ((congrArg (fun u : normalZeroOpen V => (u.val,(0 : ℂ))) (d.apply_symm_apply p)).trans hz'.symm)
    have he : (e.symm z).val = i y.val :=
      (congrArg (fun z => (e.symm z).val) hEq.symm).trans (congrArg Subtype.val (e.symm_apply_apply (inc i hi U y)))
    have hz₀ : (e.symm z).val ∈ B := hz
    have hiB : i y.val ∈ B := he ▸ hz₀
    exact ⟨p,hiB,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let y := d.symm z
    let p := e (inc i hi U y)
    have hp : p.val = (z.val,0) := (h y).trans
      (congrArg (fun u : normalZeroOpen V => (u.val,(0 : ℂ))) (d.apply_symm_apply z))
    change (z.val,(0 : ℂ)) ∈ openDiffeomorphImage e B
    have hz₀ : i y.val ∈ B := hz
    have hp₀ : (e.symm p).val = i y.val := congrArg Subtype.val (e.symm_apply_apply (inc i hi U y))
    refine ⟨p,?_,hp⟩
    change (e.symm p).val ∈ B
    exact hp₀.symm ▸ hz₀

#print axioms normalZeroOpen_openDiffeomorphImage

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
