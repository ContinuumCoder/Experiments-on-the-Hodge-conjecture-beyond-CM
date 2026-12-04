import Mumford.CubicToricRayHeightSections
import Mumford.CubicToricZeroPoleCechExact

/-! The coefficient sheaves for four-forms logarithmic along only
the exceptional boundary have vanishing second coherent cohomology. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false

def zeroPoleHeight (k : Fin 6) (p : Fin 11) : ℕ :=
  if p.val < 5 ∧ p.val ≠ k.val then 1 else 0

theorem zeroPoleHeight_cast (k : Fin 6) (p : Fin 11) :
    RayHeight.heightThreshold (zeroPoleHeight k) p = zeroPoleThreshold k p := by
  simp [RayHeight.heightThreshold,zeroPoleHeight,zeroPoleThreshold]

abbrev zeroPoleCoefficient (k : Fin 6) := RayHeight.witnessToricCoefficientModule (zeroPoleHeight k)

abbrev zeroPolePresheaf (k : Fin 6) := RayHeight.coefficientPresheaf (zeroPoleHeight k)

abbrev zeroPoleCochain (k : Fin 6) (n : ℕ) :=
  AbelianCechCochain (zeroPolePresheaf k) witnessNewtonMaximalOpens n

private theorem tupleDelete4_zero (a b d e : Fin 29) :
    ![a,b,d,e] ∘ (0 : Fin 4).succAbove = ![b,d,e] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete4_one (a b d e : Fin 29) :
    ![a,b,d,e] ∘ (0 : Fin 3).succ.succAbove = ![a,d,e] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete4_two (a b d e : Fin 29) :
    ![a,b,d,e] ∘ (0 : Fin 2).succ.succ.succAbove = ![a,b,e] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete4_three (a b d e : Fin 29) :
    ![a,b,d,e] ∘ (0 : Fin 1).succ.succ.succ.succAbove = ![a,b,d] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete3_zero (a b d : Fin 29) :
    ![a,b,d] ∘ (0 : Fin 3).succAbove = ![b,d] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete3_one (a b d : Fin 29) :
    ![a,b,d] ∘ (0 : Fin 2).succ.succAbove = ![a,d] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete3_two (a b d : Fin 29) :
    ![a,b,d] ∘ (0 : Fin 1).succ.succ.succAbove = ![a,b] := by
  funext i
  fin_cases i <;> rfl

theorem zeroPole_nativeCech_H2_exact (k : Fin 6) (c : zeroPoleCochain k 2)
    (hc : abelianCechDelta _ _ 2 c = 0) :
    ∃ b : zeroPoleCochain k 1, abelianCechDelta _ _ 1 b = c := by
  classical
  let e (a b d : Fin 29) := RayHeight.coefficientTupleExpansion (zeroPoleHeight k) 2 ![a,b,d] (c ![a,b,d])
  have hE (u : LatticeCharacter) (a b d : Fin 29) (hu : ¬ zeroPoleAllowsTriple u k a b d) :
      e a b d u = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hs
    apply hu
    intro p hp hpabd
    have hpFace : p ∈ (tupleFace 2 ![a,b,d]).val := (mem_tupleFace _ _ _).mpr (by
      intro i
      fin_cases i
      · exact hpabd.1
      · exact hpabd.2.1
      · exact hpabd.2.2)
    have hBound := RayHeight.coefficientTupleExpansion_support (zeroPoleHeight k) 2 ![a,b,d]
      (c ![a,b,d]) u hs p hpFace
    rw [zeroPoleHeight_cast] at hBound
    exact (not_le_of_gt hp) hBound
  have hClosed (a b d f : Fin 29) : e b d f - e a d f + e a b f - e a b d = 0 := by
    have h := RayHeight.coefficientTupleExpansion_delta (zeroPoleHeight k) 2 c ![a,b,d,f]
    rw [hc] at h
    simp only [Pi.zero_apply,map_zero,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
    rw [tupleDelete4_zero,tupleDelete4_one,tupleDelete4_two,tupleDelete4_three] at h
    change 0 = (1 : ℤ) • e b d f +
      ((-1 : ℤ) • e a d f + ((1 : ℤ) • e a b f + (-1 : ℤ) • e a b d)) at h
    simp only [one_zsmul,neg_one_zsmul] at h
    rw [h]
    abel
  obtain ⟨g,hg,hDiff⟩ := zeroPole_laurentCech_H2_exact k e hE hClosed
  have hSupport (a d : Fin 29) : RayHeight.coefficientSupportsFace (zeroPoleHeight k) (tupleFace 1 ![a,d]) (g a d) := by
    intro u hu p hp
    rw [zeroPoleHeight_cast]
    apply le_of_not_gt
    intro hBad
    have hMember (i : Fin 2) : rayInChart p (![a,d] i) := (mem_tupleFace 1 ![a,d] p).mp hp i
    exact (Finsupp.mem_support_iff.mp hu) (hg u a d (fun h => h p hBad ⟨hMember 0,hMember 1⟩))
  have hExists (a d : Fin 29) := RayHeight.exists_coefficientTupleExpansion (zeroPoleHeight k)
    1 ![a,d] (g a d) (hSupport a d)
  choose s hs using hExists
  have hTwo (t : Fin 2 → Fin 29) : ![t 0,t 1] = t := by
    funext i
    fin_cases i <;> rfl
  let b : zeroPoleCochain k 1 := fun t => hTwo t ▸ s (t 0) (t 1)
  have hb (a d : Fin 29) : RayHeight.coefficientTupleExpansion (zeroPoleHeight k) 1 ![a,d] (b ![a,d]) = g a d :=
    hs a d
  refine ⟨b,?_⟩
  funext t
  have hThree : ![t 0,t 1,t 2] = t := by
    funext i
    fin_cases i <;> rfl
  rw [← hThree]
  let a := t 0
  let d := t 1
  let f := t 2
  change abelianCechDelta _ _ 1 b ![a,d,f] = c ![a,d,f]
  apply (RayHeight.coefficientTupleExpansion_injective (zeroPoleHeight k) 2 ![a,d,f])
  rw [RayHeight.coefficientTupleExpansion_delta (zeroPoleHeight k) 1 b]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [tupleDelete3_zero,tupleDelete3_one,tupleDelete3_two]
  change (1 : ℤ) • RayHeight.coefficientTupleExpansion (zeroPoleHeight k) 1 ![d,f] (b ![d,f]) +
    ((-1 : ℤ) • RayHeight.coefficientTupleExpansion (zeroPoleHeight k) 1 ![a,f] (b ![a,f]) +
      (1 : ℤ) • RayHeight.coefficientTupleExpansion (zeroPoleHeight k) 1 ![a,d] (b ![a,d])) = e a d f
  rw [one_zsmul,neg_one_zsmul,one_zsmul,hb,hb,hb,hDiff]
  abel

theorem witnessToricZeroPoleCoefficient_H2_zero (k : Fin 6) :
    IsZero ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology witnessNewtonScheme) 2).obj
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (zeroPoleCoefficient k))) := by
  let K := (cechComplexFunctor witnessNewtonMaximalOpens).obj (zeroPolePresheaf k)
  have hPrev : (ComplexShape.up ℕ).prev 2 = 1 := (ComplexShape.up ℕ).prev_eq' (by rfl)
  have hNext : (ComplexShape.up ℕ).next 2 = 3 := (ComplexShape.up ℕ).next_eq' (by rfl)
  have hExact : K.ExactAt 2 := by
    rw [K.exactAt_iff' 1 2 3 hPrev hNext,ShortComplex.ab_exact_iff]
    intro x hx
    change K.d 2 3 x = 0 at hx
    let c := abelianCechCoordinates (zeroPolePresheaf k) witnessNewtonMaximalOpens 2 x
    have hc : abelianCechDelta _ _ 2 c = 0 := by
      rw [← abelianCechCoordinates_d,hx,map_zero]
    obtain ⟨b,hb⟩ := zeroPole_nativeCech_H2_exact k c hc
    let y := (abelianCechCoordinates (zeroPolePresheaf k) witnessNewtonMaximalOpens 1).symm b
    refine ⟨y,?_⟩
    change K.d 1 2 y = x
    apply (abelianCechCoordinates (zeroPolePresheaf k) witnessNewtonMaximalOpens 2).injective
    rw [abelianCechCoordinates_d,AddEquiv.apply_symm_apply,hb]
  exact hExact.isZero_homology.of_iso (witnessNewtonCechComparison (zeroPoleCoefficient k) 1).symm

#print axioms zeroPole_nativeCech_H2_exact
#print axioms witnessToricZeroPoleCoefficient_H2_zero

end
end Mumford.Cubic.Toric
