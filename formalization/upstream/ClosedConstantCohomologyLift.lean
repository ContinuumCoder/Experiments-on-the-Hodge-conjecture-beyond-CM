import MumfordUpstream.ConstantGermExtensionIso
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! A class whose actual closed restriction vanishes lifts to the
canonical extension-by-zero coefficient sheaf. -/

namespace Mumford.ClosedConstantCohomologyLift

open OAI CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Mumford.GermExtensionByZero Mumford.ConstantGermExtensionIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} (E : Set X)

local instance : HasExt.{1} (ComplexSheaves X) := HasExt.standard _

/-- Exactness of closed restriction in cohomology, with the lift expressed
on the sheaf of locally constant sections with zero boundary germs. -/
theorem exists_germSupported_lift (hE : IsClosed E) (n : ℕ)
    (a : Ext.{1} (standardConstantSheaf X) (locallyConstantSheaf X) n)
    (ha : a.comp (Ext.mk₀ (Mumford.ClosedConstantExtension.restriction E)) (add_zero n) = 0) :
    ∃ b : Ext.{1} (standardConstantSheaf X)
        ((extensionFunctor E).obj (locallyConstantSheaf X)) n,
      b.comp (Ext.mk₀ ((extensionInclusion E).app (locallyConstantSheaf X))) (add_zero n) = a := by
  obtain ⟨c,hc⟩ := Ext.covariant_sequence_exact₂ (standardConstantSheaf X)
    (Mumford.ClosedConstantExtension.sequence_shortExact E hE) a ha
  let e := constantKernelIso E
  refine ⟨c.comp (Ext.mk₀ e.hom) (add_zero n),?_⟩
  have he : e.hom ≫ (extensionInclusion E).app (locallyConstantSheaf X) =
      kernel.ι (Mumford.ClosedConstantExtension.restriction E) := by
    simp [e,constantKernelIso,extensionInclusion]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, he]
  exact hc

#print axioms exists_germSupported_lift

end
end Mumford.ClosedConstantCohomologyLift
