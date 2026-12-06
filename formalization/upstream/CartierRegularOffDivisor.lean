import MumfordUpstream.RegularConormalOffDivisor
import MumfordUpstream.RestrictedModuleSheafificationMap

/-! The canonical inclusion from ordinary forms to logarithmic forms
is an isomorphism on any open disjoint from the divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local instance offDivisorSchemeTensor (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

local instance offDivisorSheafTensor (X : Scheme.{0}) : MonoidalCategory (SheafOfModules X.ringCatSheaf) := by
  change MonoidalCategory X.Modules
  exact Monoidal.Scheme.Modules.monoidalCategory X

variable (Z : Over complexBase) {E Y : Scheme.{0}}
  (c : E ⟶ Z.left) (f : Y ⟶ Z.left) [IsOpenImmersion f]

/-- If the image of an open immersion misses the divisor, every
restriction of the defining conormal ideal on that open is the unit ideal. -/
theorem conormalIdeal_image_eq_top_of_disjoint (h : ∀ x : E, c x ∉ f.opensRange)
    (U : Y.Opens) : conormalIdeal Z c (op (f ''ᵁ U)) = ⊤ := by
  let V := f ''ᵁ U
  have hV : c ⁻¹ᵁ V = ⊥ := by
    ext x
    constructor
    · intro hx
      exact (h x (f.image_le_opensRange U hx)).elim
    · intro hx
      exact False.elim hx
  let : Subsingleton Γ(E, c ⁻¹ᵁ V) := hV.symm ▸ inferInstanceAs (Subsingleton Γ(E, ⊥))
  change RingHom.ker (c.app V).hom = ⊤
  have hOne : (1 : Γ(Z.left,V)) ∈ RingHom.ker (c.app V).hom := Subsingleton.elim _ _
  exact Ideal.eq_top_of_isUnit_mem _ hOne isUnit_one

/-- A native isomorphism of actual module sheaves off the exceptional
divisor, using the defining map of the compact log complex. -/
theorem regularToCartierLogModule_restrict_isIso (q : ℕ)
    (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (h : ∀ x : E, c x ∉ f.opensRange) :
    IsIso ((Scheme.Modules.restrictFunctor f).map (regularToCartierLogModule Z c q hI)) := by
  let sh := PresheafOfModules.sheafification (𝟙 Z.left.ringCatSheaf.obj)
  let S := Scheme.Modules.restrictFunctor f
  let r := regularToConormalKernel Z c q
  let : IsIso ((openPresheafModulesRestrict f).map r) :=
    restrictedRegularConormal_isIso Z c f q (conormalIdeal_image_eq_top_of_disjoint Z c f h)
  let : IsIso (S.map (sh.map r)) := map_sheafification_isIso_of_openMap f r
  let : IsIso (S.map (sh.map r ▷ (poleLine Z c ⊗ poleLine Z c))) :=
    map_whiskerRight_isIso_of_openMap f (sh.map r) _
  unfold regularToCartierLogModule
  rw [comp_whiskerRight, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

#print axioms conormalIdeal_image_eq_top_of_disjoint
#print axioms regularToCartierLogModule_restrict_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
