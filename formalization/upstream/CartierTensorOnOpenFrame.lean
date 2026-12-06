import MumfordUpstream.CartierOpenTensorFrameSections

/-! Tensoring with a frame over an open subscheme, expressed on the
original open without a dependent transport in later comparisons. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local instance tensorOnOpenFrameMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private theorem tensorSection_transport_bijective {X : Scheme.{0}} (M P : X.Modules)
    {U V : X.Opens} (h : V = U) (p : Γ(P,U)) :
    Function.Bijective (fun x : Γ(M,V) =>
      TensorSections.tensorSection M (P ⊗ P) V x
        (TensorSections.tensorSection P P V
          (P.val.map (eqToHom h).op p) (P.val.map (eqToHom h).op p))) →
    Function.Bijective (fun x : Γ(M,U) =>
      TensorSections.tensorSection M (P ⊗ P) U x
        (TensorSections.tensorSection P P U p p)) := by
  subst V
  have hp : P.val.map (eqToHom (rfl : U = U)).op p = p := by
    change P.val.map (𝟙 (op U)) p = p
    exact ConcreteCategory.congr_hom (P.val.map_id (op U)) p
  intro h
  rw [hp] at h
  exact h

/-- A normalized frame on the whole open subscheme yields the squared
tensor section bijection over the original open. -/
theorem tensorSection_bijective_of_restrictTopSquaredFrame {X : Scheme.{0}} (M P : X.Modules)
    (U : X.Opens) (e : P.restrict U.ι ≅ Invertible.Scheme.Modules.unitObj U.toScheme) (p : Γ(P,U))
    (hp : e.hom.val.app (op (⊤ : U.toScheme.Opens))
      (P.val.map (eqToHom U.ι_image_top).op p) = (1 : Γ(U.toScheme,⊤))) :
    Function.Bijective (fun x : Γ(M,U) =>
      TensorSections.tensorSection M (P ⊗ P) U x
        (TensorSections.tensorSection P P U p p)) := by
  apply tensorSection_transport_bijective M P U.ι_image_top p
  exact tensorSection_bijective_of_open_squaredFrame U.ι M P ⊤ e
    (P.val.map (eqToHom U.ι_image_top).op p) hp

#print axioms tensorSection_bijective_of_restrictTopSquaredFrame

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
