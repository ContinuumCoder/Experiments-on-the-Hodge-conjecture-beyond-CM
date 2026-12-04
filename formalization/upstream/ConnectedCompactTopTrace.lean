import OAI.AlgebraicTopology.Duality.Poincare.Manifold
import OAI.AlgebraicTopology.Duality.Poincare.Euclidean
import OAI.AlgebraicTopology.Duality.Poincare.ComplexManifoldTrace

/-! # Top evaluation on one nonempty open detects the global orientation -/

namespace MumfordUpstream.ConnectedCompactTopTrace

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.ComplexManifoldTrace
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Q := ModuleCat.of ℚ ℚ

variable (d : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 M] [PathConnectedSpace M]

/-- The ordinary canonical top trace is an isomorphism on a connected
complex manifold. -/
theorem topTrace_isIso : IsIso (complexManifoldTrace d (M := M)) := by
  let a := Manifold.complexManifoldPoincareDuality d (M := M) (2 * d) 0 rfl
  let b := Euclidean.rationalSingularH0Iso (TopCat.of M)
  change IsIso (ComplexManifoldCap.complexManifoldCompactSupportCap d (M := M) (2 * d) 0 rfl ≫
    CapAugmentation.rationalH0Augmentation (TopCat.of M))
  have ha : a.hom = ComplexManifoldCap.complexManifoldCompactSupportCap d (M := M) (2 * d) 0 rfl :=
    Manifold.complexManifoldPoincareDuality_hom d (M := M) (2 * d) 0 rfl
  have hb : b.hom = CapAugmentation.rationalH0Augmentation (TopCat.of M) := rfl
  rw [← ha, ← hb]
  infer_instance

/-- Extension from any nonempty connected open already surjects onto the
global top compactly supported cohomology. -/
theorem topExtension_epi (U : Opens M) [PathConnectedSpace U] :
    Epi (compactSupportOpenExtension (X := TopCat.of M) U (2 * d)) := by
  let : IsIso (complexManifoldTrace d (M := M)) := topTrace_isIso d
  let : IsIso (complexManifoldTrace d (M := U)) := topTrace_isIso d
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro c
  obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso (complexManifoldTrace d (M := U))).surjective
    (complexManifoldTrace d (M := M) c)
  refine ⟨v, (ConcreteCategory.bijective_of_isIso (complexManifoldTrace d (M := M))).injective ?_⟩
  exact (complexManifoldTrace_open_apply d U v).trans hv

/-- An identity of top trace functionals on a connected manifold can be
checked on one connected open with its literal extension map. -/
theorem topTrace_eq_of_open (U : Opens M) [PathConnectedSpace U]
    (F : compactSupportedCohomology Q (TopCat.of M) (2 * d) ⟶ Q)
    (h : compactSupportOpenExtension (X := TopCat.of M) U (2 * d) ≫ F = complexManifoldTrace d (M := U)) :
    F = complexManifoldTrace d (M := M) := by
  let : Epi (compactSupportOpenExtension (X := TopCat.of M) U (2 * d)) := topExtension_epi d U
  apply (cancel_epi (compactSupportOpenExtension (X := TopCat.of M) U (2 * d))).mp
  rw [h, complexManifoldTrace_open]

#print axioms topTrace_isIso
#print axioms topExtension_epi
#print axioms topTrace_eq_of_open

end

end MumfordUpstream.ConnectedCompactTopTrace
