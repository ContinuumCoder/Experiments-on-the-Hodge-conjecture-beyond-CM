import MumfordUpstream.CubicDegreeFiveCechRealization

/-! The residue of a degree-five logarithmic Čech representative
is the degree-four representative with the correction of opposite sign. -/

namespace MumfordUpstream.CubicDegreeFiveCechRealization

open CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicTopology.DeRham.Comparison
open CechTotalFunctor SmoothCech SmoothCechDoubleComplex

noncomputable section

variable {X ι : Type} [TopologicalSpace X] (U : ι → Opens X)
private abbrev Coeff := ModuleCat.{0} ℂ
private abbrev P (X : Type) [TopologicalSpace X] := (Opens X)ᵒᵖ ⥤ Coeff

private theorem cechCoefficientMap_anticommute {F G H J : P X}
    (a : F ⟶ G) (b : G ⟶ H) (a' : F ⟶ J) (b' : J ⟶ H)
    (h : a ≫ b = -(a' ≫ b')) (n : ℕ) (z : CechCochain F U n) :
    cechCoefficientMap U b n (cechCoefficientMap U a n z) =
      -(cechCoefficientMap U b' n (cechCoefficientMap U a' n z)) := by
  funext t
  let W := op (cechIntersection U t)
  have ht := congrArg (fun f => (f.app W).hom (z t)) h
  exact ht

/-- The Čech degree-one residue receives a minus sign because the
native residue anticommutes with the exterior differential. -/
theorem cechResidueDegreeFive_closed_equations
    {K L : CochainComplex (P X) ℕ}
    (r₃ : K.X 4 ⟶ L.X 3) (r₄ : K.X 5 ⟶ L.X 4) (r₅ : K.X 6 ⟶ L.X 5)
    (h₃ : K.d 4 5 ≫ r₄ = -(r₃ ≫ L.d 3 4))
    (h₄ : K.d 5 6 ≫ r₅ = -(r₄ ≫ L.d 4 5))
    (w : CechCochain (K.X 5) U 0) (z : CechCochain (K.X 4) U 1)
    (hδ : cechDelta (K.X 4) U 1 z = 0)
    (hW : cechCoefficientMap U (K.d 5 6) 0 w = 0)
    (hZ : cechCoefficientMap U (K.d 4 5) 1 z = cechDelta (K.X 5) U 0 w) :
    let w' := cechCoefficientMap U r₄ 0 w
    let z' := -(cechCoefficientMap U r₃ 1 z)
    cechDelta (L.X 3) U 1 z' = 0 ∧ cechCoefficientMap U (L.d 4 5) 0 w' = 0 ∧
      cechCoefficientMap U (L.d 3 4) 1 z' = cechDelta (L.X 4) U 0 w' := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [map_neg, ← cechCoefficientMap_delta, hδ, map_zero, neg_zero]
  · have hv := (cechCoefficientMap_anticommute U _ _ _ _ h₄ 0 w).symm
    rw [hW, map_zero, neg_eq_zero] at hv
    exact hv
  · have hv := cechCoefficientMap_anticommute U _ _ _ _ h₃ 1 z
    rw [map_neg, ← hv, hZ, cechCoefficientMap_delta]

#print axioms cechResidueDegreeFive_closed_equations

end
end MumfordUpstream.CubicDegreeFiveCechRealization
