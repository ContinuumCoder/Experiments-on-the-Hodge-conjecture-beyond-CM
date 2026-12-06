import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle

/-! Every irreducible component of a flat family over an integral base
is horizontal, even when the total scheme is not reduced. -/

namespace MumfordUpstream.FlatComponentDominance

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles

noncomputable section

/-- Going down carries the generic point of every irreducible component
to the generic point of the integral base. -/
theorem componentGenericPoint_image {X S : Scheme.{0}} [IsIntegral S]
    (f : X ⟶ S) [Flat f] (C : irreducibleComponents X) :
    f (componentGenericPoint X C) = genericPoint S := by
  let x := componentGenericPoint X C
  have hx : IsGenericPoint x (C : Set X) :=
    C.property.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ C.property)
  have hspec : genericPoint S ⤳ f x := (genericPoint_spec S).specializes (Set.mem_univ _)
  obtain ⟨y, hyx, hy⟩ := Flat.generalizingMap f hspec
  have hcontain : (C : Set X) ⊆ closure ({y} : Set X) := by
    rw [← show closure ({x} : Set X) = (C : Set X) from hx]
    exact specializes_iff_closure_subset.mp hyx
  have hyC : IsGenericPoint y (C : Set X) :=
    le_antisymm (C.property.2 isIrreducible_singleton.closure hcontain) hcontain
  exact (congrArg f (hx.eq hyC)).trans hy

#print axioms componentGenericPoint_image

end

end MumfordUpstream.FlatComponentDominance

