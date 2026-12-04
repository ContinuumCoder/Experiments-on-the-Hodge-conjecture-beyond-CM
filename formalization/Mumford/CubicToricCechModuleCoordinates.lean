import Mumford.CubicToricModuleSections
import Mumford.CubicToricCechAcyclic
import OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

/-! The Laurent expansion of a native Čech cochain is compatible with
the actual face maps between the constructed affine opens. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicTopology.DeRham.Comparison.SmoothCech

noncomputable section
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

abbrev coefficientPresheaf (k : Fin 5) :=
  ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (witnessToricCoefficientModule k)).obj

theorem mem_tupleFace (n : ℕ) (f : Fin (n+1) → Fin 29) (p : Fin 11) :
    p ∈ (tupleFace n f).val ↔ ∀ i, rayInChart p (f i) := by
  induction n with
  | zero =>
    change p ∈ chartRaySet (f 0) ↔ _
    rw [mem_chartRaySet]
    refine ⟨fun h i => ?_,fun h => h 0⟩
    fin_cases i
    exact h
  | succ n ih =>
    change p ∈ chartRaySet (f 0) ∩ (tupleFace n (f ∘ Fin.succ)).val ↔ _
    rw [Finset.mem_inter,mem_chartRaySet,ih]
    exact ⟨fun ⟨h₀,hTail⟩ => Fin.cases h₀ hTail,fun h => ⟨h 0,fun i => h i.succ⟩⟩

theorem tupleFace_delete_le (n : ℕ) (f : Fin (n+2) → Fin 29) (j : Fin (n+2)) :
    tupleFace (n+1) f ≤ tupleFace n (f ∘ j.succAbove) := by
  intro p hp
  exact (mem_tupleFace _ _ _).mpr (fun i => (mem_tupleFace _ _ _).mp hp (j.succAbove i))

private theorem cechIntersection_eq_openFace (n : ℕ) (f : Fin (n+1) → Fin 29) :
    cechIntersection witnessNewtonMaximalOpens f = openFace (tupleFace n f) :=
  witnessNewtonTuples_opens n f

def coefficientTupleTransport (k : Fin 5) (n : ℕ)
    (f : Fin (n+1) → Fin 29) :
    (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens f)) ≅
      (coefficientPresheaf k).obj (op (openFace (tupleFace n f))) :=
  (coefficientPresheaf k).mapIso (eqToIso (congrArg op (cechIntersection_eq_openFace n f)))

def coefficientTupleExpansion (k : Fin 5) (n : ℕ) (f : Fin (n+1) → Fin 29) :
    (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens f)) →+ (LatticeCharacter →₀ ℂ) :=
  (toricCoefficientSectionExpansion k (tupleFace n f)).comp (coefficientTupleTransport k n f).hom.hom

theorem coefficientTupleExpansion_injective (k : Fin 5) (n : ℕ) (f : Fin (n+1) → Fin 29) :
    Function.Injective (coefficientTupleExpansion k n f) :=
  (toricCoefficientSectionExpansion_injective k (tupleFace n f)).comp
    (ConcreteCategory.bijective_of_isIso (coefficientTupleTransport k n f).hom).1

theorem coefficientTupleExpansion_support (k : Fin 5) (n : ℕ) (f : Fin (n+1) → Fin 29)
    (x : (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens f))) :
    coefficientSupportsFace k (tupleFace n f) (coefficientTupleExpansion k n f x) :=
  toricCoefficientSectionExpansion_support k (tupleFace n f) ((coefficientTupleTransport k n f).hom x)

theorem exists_coefficientTupleExpansion (k : Fin 5) (n : ℕ) (f : Fin (n+1) → Fin 29)
    (g : LatticeCharacter →₀ ℂ) (hg : coefficientSupportsFace k (tupleFace n f) g) :
    ∃ x : (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens f)),
      coefficientTupleExpansion k n f x = g := by
  obtain ⟨x,hx⟩ := exists_toricCoefficientSectionExpansion k (tupleFace n f) g hg
  refine ⟨(coefficientTupleTransport k n f).inv x,?_⟩
  have h := ConcreteCategory.congr_hom (coefficientTupleTransport k n f).inv_hom_id x
  change (toricCoefficientSectionExpansion k (tupleFace n f))
    ((coefficientTupleTransport k n f).hom ((coefficientTupleTransport k n f).inv x)) = g
  exact (congrArg _ h).trans hx

theorem coefficientTupleExpansion_face (k : Fin 5) (n : ℕ) (f : Fin (n+2) → Fin 29) (j : Fin (n+2))
    (x : (coefficientPresheaf k).obj (op (cechIntersection witnessNewtonMaximalOpens (f ∘ j.succAbove)))) :
    coefficientTupleExpansion k (n+1) f
      ((coefficientPresheaf k).map (homOfLE (cechIntersection_le_precomp witnessNewtonMaximalOpens f j.succAbove)).op x) =
        coefficientTupleExpansion k n (f ∘ j.succAbove) x := by
  let F := coefficientPresheaf k
  let S := tupleFace (n+1) f
  let T := tupleFace n (f ∘ j.succAbove)
  let h := tupleFace_delete_le n f j
  let γ := eqToHom (congrArg op (cechIntersection_eq_openFace n (f ∘ j.succAbove)))
  let δ := eqToHom (congrArg op (cechIntersection_eq_openFace (n+1) f))
  let α := (homOfLE (cechIntersection_le_precomp witnessNewtonMaximalOpens f j.succAbove)).op
  let β := (homOfLE (openFace_le h)).op
  have he : F.map α ≫ F.map δ = F.map γ ≫ F.map β := by
    rw [← F.map_comp,← F.map_comp]
    congr 1
  change toricCoefficientSectionExpansion k S ((F.map δ) ((F.map α) x)) =
    toricCoefficientSectionExpansion k T ((F.map γ) x)
  rw [show (F.map δ) ((F.map α) x) = (F.map β) ((F.map γ) x) from ConcreteCategory.congr_hom he x]
  exact toricCoefficientSectionExpansion_restrict k h ((F.map γ) x)

theorem coefficientTupleExpansion_delta (k : Fin 5) (n : ℕ)
    (c : AbelianCechCochain (coefficientPresheaf k) witnessNewtonMaximalOpens n)
    (f : Fin (n+2) → Fin 29) :
    coefficientTupleExpansion k (n+1) f (abelianCechDelta _ _ n c f) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ j.val • coefficientTupleExpansion k n (f ∘ j.succAbove) (c (f ∘ j.succAbove)) := by
  rw [abelianCechDelta,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,coefficientTupleExpansion_face]

#print axioms coefficientTupleExpansion_delta

end
end Mumford.Cubic.Toric
