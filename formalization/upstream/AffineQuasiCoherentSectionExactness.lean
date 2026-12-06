import MumfordUpstream.AffineQuasiCoherentSectionMaps
import OAI.AlgebraicGeometry.Picard.PoincareBundle.TildeExact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The short exact sequence of associated module sheaves is detected by
the short exact sequence of their affine global sections. -/

namespace MumfordUpstream.AffineQuasiCoherentSectionMaps

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Picard.PoincareBundle.TildeExact

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A : CommRingCat.{0}} (S : ShortComplex (Spec A).Modules)

theorem shortExact_of_sections
    (h₁ : IsIso S.X₁.fromTildeΓ) (h₂ : IsIso S.X₂.fromTildeΓ) (h₃ : IsIso S.X₃.fromTildeΓ)
    (h : (S.map moduleSpecΓFunctor).ShortExact) : S.ShortExact := by
  let G := moduleSpecΓFunctor (R := A)
  let F := tilde.functor A
  let a := tilde.adjunction (R := A)
  let : PreservesFiniteLimits F := tilde_preservesFiniteLimits
  let : F.IsLeftAdjoint := a.isLeftAdjoint
  have H : ((S.map G).map F).ShortExact := h.map_of_exact F
  let e : (S.map G).map F ≅ S := ShortComplex.isoMk
    (asIso S.X₁.fromTildeΓ) (asIso S.X₂.fromTildeΓ) (asIso S.X₃.fromTildeΓ)
    (a.counit.naturality S.f).symm (a.counit.naturality S.g).symm
  exact ShortComplex.shortExact_of_iso e H

#print axioms shortExact_of_sections

end
end MumfordUpstream.AffineQuasiCoherentSectionMaps
