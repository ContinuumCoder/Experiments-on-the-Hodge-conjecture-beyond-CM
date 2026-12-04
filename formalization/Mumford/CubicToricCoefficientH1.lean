import Mumford.CubicToricCechModuleCoordinates
import Mumford.CubicToricCechSections

/-! First coherent cohomology of the five native coefficient modules
vanishes on the constructed Newton scheme. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false

abbrev witnessCoefficientCechCochain (k : Fin 5) (n : ℕ) :=
  AbelianCechCochain (coefficientPresheaf k) witnessNewtonMaximalOpens n

private theorem tupleDelete3_zero (a b c : Fin 29) :
    (![a,b,c] ∘ (0 : Fin 3).succAbove) = ![b,c] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete3_one (a b c : Fin 29) :
    (![a,b,c] ∘ (0 : Fin 2).succ.succAbove) = ![a,c] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete3_two (a b c : Fin 29) :
    (![a,b,c] ∘ (0 : Fin 1).succ.succ.succAbove) = ![a,b] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete2_zero (a b : Fin 29) : (![a,b] ∘ (0 : Fin 2).succAbove) = ![b] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete2_one (a b : Fin 29) : (![a,b] ∘ (0 : Fin 1).succ.succAbove) = ![a] := by
  funext i
  fin_cases i <;> rfl

theorem witnessCoefficientCech_one_cocycle_is_boundary (k : Fin 5)
    (c : witnessCoefficientCechCochain k 1)
    (hc : abelianCechDelta _ _ 1 c = 0) :
    ∃ b : witnessCoefficientCechCochain k 0, abelianCechDelta _ _ 0 b = c := by
  classical
  let e (a b : Fin 29) := coefficientTupleExpansion k 1 ![a,b] (c ![a,b])
  have hE (u : LatticeCharacter) (a b : Fin 29) (hu : ¬ overlapAllowsCharacter u k a b) :
      e a b u = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hs
    apply hu
    intro p hp hpab
    have hpFace : p ∈ (tupleFace 1 ![a,b]).val := (mem_tupleFace _ _ _).mpr (by
      intro i
      fin_cases i
      · exact hpab.1
      · exact hpab.2)
    exact (not_le_of_gt hp) (coefficientTupleExpansion_support k 1 ![a,b] (c ![a,b]) u hs p hpFace)
  have hClosed (a b d : Fin 29) : e a b + e b d = e a d := by
    have h := coefficientTupleExpansion_delta k 1 c ![a,b,d]
    rw [hc] at h
    simp only [Pi.zero_apply,map_zero, Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
    change 0 = _ at h
    rw [tupleDelete3_zero,tupleDelete3_one,tupleDelete3_two] at h
    change 0 = (1 : ℤ) • e b d + ((-1 : ℤ) • e a d + (1 : ℤ) • e a b) at h
    simp only [one_zsmul,neg_one_zsmul] at h
    calc
      e a b + e b d = (e b d + (-e a d + e a b)) + e a d := by abel
      _ = e a d := by rw [← h,zero_add]
  obtain ⟨f,hf,hDiff⟩ := laurentCech_H1_exact k e hE (fun u a b d _ => DFunLike.congr_fun (hClosed a b d) u)
  have hSupport (a : Fin 29) : coefficientSupportsFace k (tupleFace 0 ![a]) (f a) := by
    intro u hu p hp
    apply le_of_not_gt
    intro hBad
    have hMember : rayInChart p a := (mem_tupleFace 0 ![a] p).mp hp 0
    exact (Finsupp.mem_support_iff.mp hu) (hf u a (fun h => h p hBad hMember))
  have hExists (a : Fin 29) := exists_coefficientTupleExpansion k 0 ![a] (f a) (hSupport a)
  choose s hs using hExists
  have hOne (t : Fin 1 → Fin 29) : ![t 0] = t := by
    funext i
    fin_cases i
    rfl
  let b : witnessCoefficientCechCochain k 0 := fun t => hOne t ▸ s (t 0)
  have hb (a : Fin 29) : coefficientTupleExpansion k 0 ![a] (b ![a]) = f a := hs a
  refine ⟨b,?_⟩
  funext t
  have hTwo : ![t 0,t 1] = t := by
    funext i
    fin_cases i <;> rfl
  rw [← hTwo]
  let a := t 0
  let d := t 1
  change abelianCechDelta _ _ 0 b ![a,d] = c ![a,d]
  apply (coefficientTupleExpansion_injective k 1 ![a,d])
  rw [coefficientTupleExpansion_delta k 0 b]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [tupleDelete2_zero,tupleDelete2_one]
  change (1 : ℤ) • coefficientTupleExpansion k 0 ![d] (b ![d]) +
    (-1 : ℤ) • coefficientTupleExpansion k 0 ![a] (b ![a]) = e a d
  rw [one_zsmul,neg_one_zsmul,hb,hb,← sub_eq_add_neg,← hDiff]

theorem witnessToricCoefficient_H1_zero (k : Fin 5) :
    IsZero ((CategoryTheory.Sheaf.functorH
      (Opens.grothendieckTopology witnessNewtonScheme) 1).obj
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (witnessToricCoefficientModule k))) := by
  let K := (cechComplexFunctor witnessNewtonMaximalOpens).obj (coefficientPresheaf k)
  have hPrev : (ComplexShape.up ℕ).prev 1 = 0 := (ComplexShape.up ℕ).prev_eq' (by rfl)
  have hNext : (ComplexShape.up ℕ).next 1 = 2 := (ComplexShape.up ℕ).next_eq' (by rfl)
  have hExact : K.ExactAt 1 := by
    rw [K.exactAt_iff' 0 1 2 hPrev hNext,ShortComplex.ab_exact_iff]
    intro x hx
    change K.d 1 2 x = 0 at hx
    let c := abelianCechCoordinates (coefficientPresheaf k) witnessNewtonMaximalOpens 1 x
    have hc : abelianCechDelta _ _ 1 c = 0 := by
      rw [← abelianCechCoordinates_d, hx, map_zero]
    obtain ⟨b,hb⟩ := witnessCoefficientCech_one_cocycle_is_boundary k c hc
    let y := (abelianCechCoordinates (coefficientPresheaf k) witnessNewtonMaximalOpens 0).symm b
    refine ⟨y,?_⟩
    change K.d 0 1 y = x
    apply (abelianCechCoordinates (coefficientPresheaf k) witnessNewtonMaximalOpens 1).injective
    rw [abelianCechCoordinates_d,AddEquiv.apply_symm_apply,hb]
  exact hExact.isZero_homology.of_iso (witnessNewtonCechComparison (witnessToricCoefficientModule k) 0).symm

#print axioms witnessToricCoefficient_H1_zero

end
end Mumford.Cubic.Toric
