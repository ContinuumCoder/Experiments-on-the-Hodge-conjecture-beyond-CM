import MumfordUpstream.ClosedCechAugmentation
import OAI.Analysis.DifferentialForms.Manifold.CochainAugmentation

/-! The ordinary closed-cover Čech resolution of the locally constant
sheaf, with actual intersection restriction maps. -/

namespace Mumford.ClosedCechResolution

open OAI CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.Analysis.DifferentialForms.Manifold.CochainAugmentation
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Mumford.ClosedCechAugmentation Mumford.ClosedCechSheafRows

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} {I : Type} (Z : I → Set X)

/-- The closed intersection complex begins with the single strata. -/
def complex : CochainComplex (X.Sheaf (ModuleCat ℂ)) ℕ :=
  CochainComplex.of (fun n => rowSheaf Z (n + 1)) (fun n => d Z (n + 1))
    (fun n => d_squared Z (n + 1))

theorem complex_d (n : ℕ) : (complex Z).d n (n + 1) = d Z (n + 1) := by
  exact CochainComplex.of_d (fun j => rowSheaf Z (j + 1)) (fun j => d Z (j + 1)) n

private theorem closed_augmentation_comp_d : d Z 0 ≫ (complex Z).d 0 1 = 0 := by
  rw [complex_d]
  exact d_squared Z 0

private def augmentationZeroRow :
    (CochainComplex.single₀ (X.Sheaf (ModuleCat ℂ))).obj (rowSheaf Z 0) ⟶ complex Z :=
  (CochainComplex.fromSingle₀Equiv (complex Z) (rowSheaf Z 0)).symm
    ⟨d Z 0,closed_augmentation_comp_d Z⟩

private def initialIso : rowSheaf Z 0 ≅ locallyConstantSheaf X :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat ℂ)).preimageIso
    (zeroRowPresheafIso Z)

def augmentation :
    (CochainComplex.single₀ (X.Sheaf (ModuleCat ℂ))).obj
      (locallyConstantSheaf X) ⟶ complex Z :=
  (CochainComplex.single₀ (X.Sheaf (ModuleCat ℂ))).map (initialIso Z).inv ≫ augmentationZeroRow Z

variable [Finite I]

theorem augmentationZeroRow_quasiIso (hZ : ∀ i, IsClosed (Z i))
    (hcover : ∀ x : X, ∃ i, x ∈ Z i) : QuasiIso (augmentationZeroRow Z) := by
  have : Mono (d Z 0) := by
    apply (TopCat.Sheaf.forget (ModuleCat ℂ) X).mono_of_mono_map
    change Mono (dPresheaf Z 0)
    have (U : (Opens X)ᵒᵖ) : Mono ((dPresheaf Z 0).app U) :=
      ConcreteCategory.mono_of_injective _ (augmentation_injective Z hcover)
    exact NatTrans.mono_of_mono_app _
  have hlim : IsLimit (KernelFork.ofι (d Z 0) (closed_augmentation_comp_d Z)) := by
    change IsLimit (KernelFork.ofι (d Z 0) (d_squared Z 0))
    exact (row_exact Z hZ hcover 0).fIsKernel
  apply cochainAugmentation_quasiIso _ _ _ hlim
  intro n
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel (n + 1) (n + 2) from rfl))).2
  let A := (complex Z).sc' n (n + 1) (n + 2)
  let B := ShortComplex.mk (d Z (n + 1)) (d Z (n + 2)) (d_squared Z (n + 1))
  have e : A ≅ B := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change 𝟙 _ ≫ d Z (n + 1) = (complex Z).d n (n + 1) ≫ 𝟙 _
      rw [complex_d, Category.id_comp, Category.comp_id])
    (by
      change 𝟙 _ ≫ d Z (n + 2) = (complex Z).d (n + 1) (n + 2) ≫ 𝟙 _
      rw [complex_d, Category.id_comp, Category.comp_id])
  exact ShortComplex.exact_of_iso e.symm (row_exact Z hZ hcover (n + 1))

/-- The actual closed Čech complex resolves the ambient constant complex sheaf. -/
theorem augmentation_quasiIso (hZ : ∀ i, IsClosed (Z i))
    (hcover : ∀ x : X, ∃ i, x ∈ Z i) : QuasiIso (augmentation Z) := by
  have := augmentationZeroRow_quasiIso Z hZ hcover
  unfold augmentation
  exact quasiIso_comp _ _

#print axioms augmentation_quasiIso

end
end Mumford.ClosedCechResolution
