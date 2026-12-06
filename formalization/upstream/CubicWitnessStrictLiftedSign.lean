import MumfordUpstream.CubicWitnessAlgebraicStrictTransform
import MumfordUpstream.CubicWitnessModificationSign
import MumfordUpstream.CubicCompactDivisorSignScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The covering involution preserves the algebraic strict transform. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev a := witnessCompactModificationInvolution h₀ h₁ hA hdet D hD
private abbrev d := cubicDivisorToAmbient witnessCoefficients

/-- The deck involution of the compact modification induces a morphism of the strict transform. -/
theorem exists_witnessStrictLiftedSign :
    ∃ f : witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD ⟶
        witnessGlobalAlgebraicStrictTransform h₀ h₁ hA hdet D hD,
      f ≫ witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD =
        witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD ≫ (a h₀ h₁ hA hdet D hD).global := by
  let m := (M h₀ h₁ hA hdet D hD).toBase
  let s := (a h₀ h₁ hA hdet D hD).global
  let c := cubicDivisorSign witnessCoefficients
  let p := pullback.fst m d
  let q := pullback.snd m d
  have hpq : p ≫ m = q ≫ d := pullback.condition
  have hc : (p ≫ s) ≫ m = (q ≫ c) ≫ d := by
    rw [Category.assoc, (a h₀ h₁ hA hdet D hD).global_over, ← Category.assoc, hpq,
      Category.assoc]
    change q ≫ d ≫ cubicAmbientSign = (q ≫ c) ≫ d
    have hC : c ≫ d = d ≫ cubicAmbientSign := cubicDivisorSign_inclusion witnessCoefficients
    rw [← hC, ← Category.assoc]
  let t := pullback.lift (p ≫ s) (q ≫ c) hc
  have ht : t ≫ p = p ≫ s := pullback.lift_fst _ _ _
  let V := witnessGlobalRegularPullback h₀ h₁ hA hdet D hD
  have hv : Set.range (V.ι ≫ t) ⊆ Set.range V.ι := by
    rintro _ ⟨w, rfl⟩
    have htw : t (V.ι w) ∈ V := by
      change m (p (t (V.ι w))) ∈ witnessModelOutside
      have hw₁ : p (t (V.ι w)) = s (p (V.ι w)) := congrArg (fun u => u (V.ι w)) ht
      have hw₂ : m (s (p (V.ι w))) = cubicAmbientSign (m (p (V.ι w))) :=
        congrArg (fun u => u (p (V.ι w))) (a h₀ h₁ hA hdet D hD).global_over
      rw [hw₁,hw₂]
      exact cubicAmbientSign_outside w.property
    exact ⟨⟨t (V.ι w), htw⟩, rfl⟩
  let u := IsOpenImmersion.lift V.ι (V.ι ≫ t) hv
  let f := witnessGlobalStrictParameter h₀ h₁ hA hdet D hD
  have hu : u ≫ f = f ≫ s := by
    change u ≫ V.ι ≫ p = (V.ι ≫ p) ≫ s
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, ht, Category.assoc]
  have hK : f.ker ≤ (f ≫ s).ker := hu ▸ u.le_ker_comp f
  have h : (f.imageι).ker ≤ (f.imageι ≫ s).ker := by
    have hi : (f.imageι).ker = f.ker := Scheme.IdealSheafData.ker_subschemeι _
    rw [Scheme.Hom.ker_comp, hi, ← Scheme.Hom.ker_comp]
    exact hK
  exact ⟨IsClosedImmersion.lift f.imageι (f.imageι ≫ s) h, IsClosedImmersion.lift_fac _ _ _⟩

#print axioms exists_witnessStrictLiftedSign

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
