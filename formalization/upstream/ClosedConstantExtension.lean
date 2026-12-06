import OAI.AlgebraicGeometry.Comparison.Betti.ConstantPullbackNormalization
import Mathlib.Topology.Sheaves.LocallySurjective

/-! The constant sheaf on a closed subset is the quotient of the ambient
constant sheaf by extension by zero from the open complement. The proof
constructs local lifts of the literal locally constant functions. -/

namespace Mumford.ClosedConstantExtension

open OAI CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} (E : Set X)

def inclusion : TopCat.of E ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def restriction := ConstantPullbackNormalization.locallyConstantDirectImage (inclusion E)

private abbrev preimage (U : Opens X) : Opens (TopCat.of E) :=
  (Opens.map (inclusion E)).obj U

/-- A closed-subset constant section lifts in a neighborhood of each
ambient point by a literal constant function. -/
theorem restriction_epi (hE : IsClosed E) : Epi (restriction E) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (restriction E)).1
  apply (TopCat.Presheaf.isLocallySurjective_iff (restriction E).hom).2
  intro U s x hxU
  change LocallyConstant (preimage E U) ℂ at s
  by_cases hxE : x ∈ E
  · let x₀ : preimage E U := ⟨⟨x,hxE⟩,hxU⟩
    let P : Set (preimage E U) := {y | s y = s x₀}
    have hP : IsOpen P := s.isLocallyConstant.isOpen_fiber (s x₀)
    obtain ⟨W,hW,hPW⟩ := isOpen_induced_iff.mp hP
    obtain ⟨A,hA,hWA⟩ := isOpen_induced_iff.mp hW
    let V : Opens X := U ⊓ ⟨A,hA⟩
    have hle : V ≤ U := inf_le_left
    have hxA : x ∈ A := by
      have hx₀ : x₀ ∈ P := rfl
      rw [← hPW, ← hWA] at hx₀
      exact hx₀
    refine ⟨V,hle,⟨LocallyConstant.const V (s x₀),?_⟩,⟨hxU,hxA⟩⟩
    apply LocallyConstant.ext
    intro y
    let y₀ : preimage E U := ⟨y.val,hle y.property⟩
    change s x₀ = s y₀
    symm
    change y₀ ∈ P
    rw [← hPW, ← hWA]
    exact y.property.2
  · let V : Opens X := U ⊓ ⟨Eᶜ,hE.isOpen_compl⟩
    have hle : V ≤ U := inf_le_left
    refine ⟨V,hle,⟨LocallyConstant.const V 0,?_⟩,⟨hxU,hxE⟩⟩
    apply LocallyConstant.ext
    intro y
    exact (y.property.2 y.val.property).elim

/-- The canonical extension by zero of the constant coefficients from
the open complement, described by zero restriction to the closed subset. -/
def extensionByZero : X.Sheaf (ModuleCat ℂ) := kernel (restriction E)

def sequence : ShortComplex (X.Sheaf (ModuleCat ℂ)) :=
  ShortComplex.mk (kernel.ι (restriction E)) (restriction E) (kernel.condition _)

/-- The actual sequence with closed restriction and its kernel is short exact. -/
theorem sequence_shortExact (hE : IsClosed E) : (sequence E).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (restriction E))
  mono_f := inferInstanceAs (Mono (kernel.ι (restriction E)))
  epi_g := restriction_epi E hE

#print axioms sequence_shortExact

end
end Mumford.ClosedConstantExtension
