import Mathlib.Topology.Homotopy.Lifting

/-! The elementary covering monodromy lemmas used here, written with the
path-lifting API shared by both toolchains. The proofs follow Mathlib's
`IsCoveringMap.monodromy` in `Mathlib.Topology.Homotopy.Lifting`. -/

namespace Mumford.CoveringPathTransport

open Set
open scoped unitInterval

noncomputable section

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : E → X} (cov : IsCoveringMap p)

/-- The endpoint of the lift starting at a specified point of the fibre. -/
def transport {x y : X} (γ : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) : p ⁻¹' {y} :=
  γ.lift (fun c : Path x y => ⟨cov.liftPath c e (c.source.trans e.2.symm) 1,
    (congrFun (cov.liftPath_lifts c e (c.source.trans e.2.symm)) 1).trans c.target⟩)
    (fun _ _ h => Subtype.ext (cov.liftPath_apply_one_eq_of_homotopicRel h ..))

theorem transport_eq_apply_one {x y : X} {γ : Path x y} {e : p ⁻¹' {x}} {Γ : C(I, E)}
    (hΓ : p ∘ Γ = γ) (h0 : Γ 0 = e) :
    (transport cov (.mk γ) e : E) = Γ 1 := by
  rw [show Γ = cov.liftPath γ e (γ.source.trans e.2.symm) from (cov.eq_liftPath_iff' ..).mpr ⟨hΓ,h0⟩]
  rfl

theorem transport_refl {x : X} : transport cov (.refl x) = id :=
  funext fun e => Subtype.ext (congrArg (fun f : C(I,E) => f 1) (cov.liftPath_const e.2.symm))

theorem transport_trans {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (η : Path.Homotopic.Quotient y z) (e : p ⁻¹' {x}) :
    transport cov (γ.trans η) e = transport cov η (transport cov γ e) := by
  obtain ⟨γ⟩ := γ
  obtain ⟨η⟩ := η
  exact Subtype.ext ((congrArg (fun f : C(I,E) => f 1) (cov.liftPath_trans e.2.symm γ η)).trans (Path.target _))

theorem transport_bijective {x y : X} (γ : Path.Homotopic.Quotient x y) :
    Function.Bijective (transport cov γ) := by
  have hi (e : p ⁻¹' {x}) : transport cov γ.symm (transport cov γ e) = e := by
    rw [← transport_trans, Path.Homotopic.Quotient.trans_symm, transport_refl]
    rfl
  have hs (e : p ⁻¹' {y}) : transport cov γ (transport cov γ.symm e) = e := by
    rw [← transport_trans, Path.Homotopic.Quotient.symm_trans, transport_refl]
    rfl
  exact ⟨(show Function.LeftInverse (transport cov γ.symm) (transport cov γ) from hi).injective,
    (show Function.RightInverse (transport cov γ.symm) (transport cov γ) from hs).surjective⟩

#print axioms transport_bijective

end

end Mumford.CoveringPathTransport
