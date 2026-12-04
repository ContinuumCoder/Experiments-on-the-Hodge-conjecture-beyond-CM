import Mumford.CubicToricZeroPoleConnected
import Mumford.CubicToricZeroPoleH2

/-! First coherent cohomology of the no-pole coefficient modules.
For the top log form all five old boundary rays use threshold one. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false

def zeroPoleAllowsChart (u : LatticeCharacter) (k : Fin 6) (a : Fin 29) : Prop :=
  ∀ p, zeroPoleBad u k p → ¬ rayInChart p a

private theorem everyRayInChart (p : Fin 11) : ∃ a : Fin 29, rayInChart p a := by
  revert p
  decide

theorem zeroPole_characterCech_H1_exact {A : Type*} [AddCommGroup A]
    (u : LatticeCharacter) (k : Fin 6) (e : Fin 29 → Fin 29 → A)
    (he : ∀ a b, ¬ zeroPoleAllowsPair u k a b → e a b = 0)
    (hClosed : ∀ a b d, e a b + e b d = e a d) :
    ∃ f : Fin 29 → A, (∀ a, ¬ zeroPoleAllowsChart u k a → f a = 0) ∧
      ∀ a b, e a b = f b - f a := by
  classical
  have hVan (a b : Fin 29) (p : Fin 11) (hp : zeroPoleBad u k p)
      (ha : rayInChart p a) (hb : rayInChart p b) : e a b = 0 :=
    he a b (fun H => H p hp ⟨ha,hb⟩)
  have hPrimitive (a₀ a b : Fin 29) : e a b = e a₀ b - e a₀ a := by
    rw [← hClosed a₀ a b, add_comm (e a₀ a), add_sub_cancel_right]
  by_cases hBad : ∃ p, zeroPoleBad u k p
  · obtain ⟨r,hr,hReach⟩ := zeroPole_exists_badRay_root u k hBad
    obtain ⟨a₀,ha₀⟩ := everyRayInChart r
    refine ⟨e a₀,?_,hPrimitive a₀⟩
    intro a ha
    unfold zeroPoleAllowsChart at ha
    push_neg at ha
    obtain ⟨p,hp,hpA⟩ := ha
    have hEq (q : Fin 11) (hPath : Relation.ReflTransGen (zeroPoleRayStep u k) r q) :
        ∀ c, rayInChart q c → e a₀ c = 0 := by
      induction hPath with
      | refl => exact fun c hc => hVan a₀ c r hr ha₀ hc
      | @tail q s _ hEdge hEq' =>
        intro c hc
        obtain ⟨hq,hs,b,hqb,hsb⟩ := hEdge
        rw [← hClosed a₀ b c,hEq' b hqb,hVan b c s hs hsb hc,add_zero]
    exact hEq p (hReach p hp) a hpA
  · refine ⟨e 0,?_,hPrimitive 0⟩
    intro a ha
    exact (ha (fun p hp => (hBad ⟨p,hp⟩).elim)).elim

theorem zeroPole_laurentCech_H1_exact {A : Type*} [AddCommGroup A] (k : Fin 6)
    (e : Fin 29 → Fin 29 → LatticeCharacter →₀ A)
    (he : ∀ u a b, ¬ zeroPoleAllowsPair u k a b → e a b u = 0)
    (hClosed : ∀ a b d, e a b + e b d = e a d) :
    ∃ f : Fin 29 → LatticeCharacter →₀ A,
      (∀ u a, ¬ zeroPoleAllowsChart u k a → f a u = 0) ∧
      ∀ a b, e a b = f b - f a := by
  classical
  let S : Finset LatticeCharacter := Finset.univ.biUnion fun a : Fin 29 =>
    Finset.univ.biUnion fun b : Fin 29 => (e a b).support
  have hOutside (u : LatticeCharacter) (h : u ∉ S) (a b : Fin 29) : e a b u = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hs
    exact h (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ a,Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ b,hs⟩⟩)
  have hCoeff (u : LatticeCharacter) := zeroPole_characterCech_H1_exact u k (fun a b => e a b u)
    (he u) (fun a b d => DFunLike.congr_fun (hClosed a b d) u)
  let c (a : Fin 29) (u : LatticeCharacter) := if u ∈ S then (hCoeff u).choose a else 0
  let f (a : Fin 29) : LatticeCharacter →₀ A := Finsupp.onFinset S (c a) (fun u h => by
    by_contra hS
    exact h (if_neg hS))
  refine ⟨f,?_,?_⟩
  · intro u a ha
    change c a u = 0
    by_cases h : u ∈ S
    · exact (if_pos h).trans ((hCoeff u).choose_spec.1 a ha)
    · exact if_neg h
  · intro a b
    ext u
    change e a b u = c b u - c a u
    by_cases h : u ∈ S
    · simpa only [c,if_pos h] using (hCoeff u).choose_spec.2 a b
    · simp [c,h,hOutside u h a b]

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

private theorem tupleDelete2_zero (a b : Fin 29) :
    ![a,b] ∘ (0 : Fin 2).succAbove = ![b] := by
  funext i
  fin_cases i <;> rfl

private theorem tupleDelete2_one (a b : Fin 29) :
    ![a,b] ∘ (0 : Fin 1).succ.succAbove = ![a] := by
  funext i
  fin_cases i <;> rfl

theorem rayHeight_nativeCech_H1_exact (k : RayHeight.RayHeight)
    (hLaurent : ∀ e : Fin 29 → Fin 29 → LatticeCharacter →₀ ℂ,
      (∀ u a b p, characterPairing u p < RayHeight.heightThreshold k p →
        rayInChart p a → rayInChart p b → e a b u = 0) →
      (∀ a b d, e a b + e b d = e a d) →
      ∃ f : Fin 29 → LatticeCharacter →₀ ℂ,
        (∀ u a p, characterPairing u p < RayHeight.heightThreshold k p →
          rayInChart p a → f a u = 0) ∧ ∀ a b, e a b = f b - f a)
    (c : AbelianCechCochain (RayHeight.coefficientPresheaf k) witnessNewtonMaximalOpens 1)
    (hc : abelianCechDelta _ _ 1 c = 0) :
    ∃ b : AbelianCechCochain (RayHeight.coefficientPresheaf k) witnessNewtonMaximalOpens 0,
      abelianCechDelta _ _ 0 b = c := by
  classical
  let e (a b : Fin 29) := RayHeight.coefficientTupleExpansion k 1 ![a,b] (c ![a,b])
  have hE (u : LatticeCharacter) (a b : Fin 29) (p : Fin 11)
      (hp : characterPairing u p < RayHeight.heightThreshold k p)
      (ha : rayInChart p a) (hb : rayInChart p b) : e a b u = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hs
    have hpFace : p ∈ (tupleFace 1 ![a,b]).val := (mem_tupleFace _ _ _).mpr (by
      intro i
      fin_cases i
      · exact ha
      · exact hb)
    have hBound := RayHeight.coefficientTupleExpansion_support k 1 ![a,b]
      (c ![a,b]) u hs p hpFace
    exact (not_le_of_gt hp) hBound
  have hClosed (a b d : Fin 29) : e a b + e b d = e a d := by
    have h := RayHeight.coefficientTupleExpansion_delta k 1 c ![a,b,d]
    rw [hc] at h
    simp only [Pi.zero_apply,map_zero,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
    rw [tupleDelete3_zero,tupleDelete3_one,tupleDelete3_two] at h
    change 0 = (1 : ℤ) • e b d + ((-1 : ℤ) • e a d + (1 : ℤ) • e a b) at h
    simp only [one_zsmul,neg_one_zsmul] at h
    calc
      e a b + e b d = (e b d + (-e a d + e a b)) + e a d := by abel
      _ = e a d := by rw [← h,zero_add]
  obtain ⟨f,hf,hDiff⟩ := hLaurent e hE hClosed
  have hSupport (a : Fin 29) : RayHeight.coefficientSupportsFace k (tupleFace 0 ![a]) (f a) := by
    intro u hu p hp
    apply le_of_not_gt
    intro hBad
    have hMember : rayInChart p a := (mem_tupleFace 0 ![a] p).mp hp 0
    exact (Finsupp.mem_support_iff.mp hu) (hf u a p hBad hMember)
  have hExists (a : Fin 29) := RayHeight.exists_coefficientTupleExpansion k
    0 ![a] (f a) (hSupport a)
  choose s hs using hExists
  have hOne (t : Fin 1 → Fin 29) : ![t 0] = t := by
    funext i
    fin_cases i
    rfl
  let b : AbelianCechCochain (RayHeight.coefficientPresheaf k) witnessNewtonMaximalOpens 0 :=
    fun t => hOne t ▸ s (t 0)
  have hb (a : Fin 29) : RayHeight.coefficientTupleExpansion k 0 ![a] (b ![a]) = f a := hs a
  refine ⟨b,?_⟩
  funext t
  have hTwo : ![t 0,t 1] = t := by
    funext i
    fin_cases i <;> rfl
  rw [← hTwo]
  let a := t 0
  let d := t 1
  change abelianCechDelta _ _ 0 b ![a,d] = c ![a,d]
  apply (RayHeight.coefficientTupleExpansion_injective k 1 ![a,d])
  rw [RayHeight.coefficientTupleExpansion_delta k 0 b]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [tupleDelete2_zero,tupleDelete2_one]
  change (1 : ℤ) • RayHeight.coefficientTupleExpansion k 0 ![d] (b ![d]) +
    (-1 : ℤ) • RayHeight.coefficientTupleExpansion k 0 ![a] (b ![a]) = e a d
  rw [one_zsmul,neg_one_zsmul,hb,hb,← sub_eq_add_neg,← hDiff]

theorem zeroPole_nativeCech_H1_exact (k : Fin 6) (c : zeroPoleCochain k 1)
    (hc : abelianCechDelta _ _ 1 c = 0) :
    ∃ b : zeroPoleCochain k 0, abelianCechDelta _ _ 0 b = c := by
  apply rayHeight_nativeCech_H1_exact (zeroPoleHeight k) _ c hc
  intro e he hClosed
  obtain ⟨f,hf,hDiff⟩ := zeroPole_laurentCech_H1_exact k e (fun u a b h => by
    classical
    unfold zeroPoleAllowsPair at h
    push_neg at h
    obtain ⟨p,hp,hBoth⟩ := h
    exact he u a b p (by simpa only [zeroPoleBad,zeroPoleHeight_cast] using hp) hBoth.1 hBoth.2) hClosed
  exact ⟨f,fun u a p hp ha =>
    hf u a (fun h => h p (by simpa only [zeroPoleBad,zeroPoleHeight_cast] using hp) ha),hDiff⟩

theorem witnessToricCoefficient_H1_zero_of_native_exact (k : RayHeight.RayHeight)
    (hNative : ∀ c : AbelianCechCochain (RayHeight.coefficientPresheaf k) witnessNewtonMaximalOpens 1,
      abelianCechDelta _ _ 1 c = 0 →
      ∃ b : AbelianCechCochain (RayHeight.coefficientPresheaf k) witnessNewtonMaximalOpens 0,
        abelianCechDelta _ _ 0 b = c) :
    IsZero ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology witnessNewtonScheme) 1).obj
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj
        (RayHeight.witnessToricCoefficientModule k))) := by
  let F := RayHeight.coefficientPresheaf k
  let K := (cechComplexFunctor witnessNewtonMaximalOpens).obj F
  have hPrev : (ComplexShape.up ℕ).prev 1 = 0 := (ComplexShape.up ℕ).prev_eq' (by rfl)
  have hNext : (ComplexShape.up ℕ).next 1 = 2 := (ComplexShape.up ℕ).next_eq' (by rfl)
  have hExact : K.ExactAt 1 := by
    rw [K.exactAt_iff' 0 1 2 hPrev hNext,ShortComplex.ab_exact_iff]
    intro x hx
    change K.d 1 2 x = 0 at hx
    let c := abelianCechCoordinates F witnessNewtonMaximalOpens 1 x
    have hc : abelianCechDelta _ _ 1 c = 0 := by
      rw [← abelianCechCoordinates_d,hx,map_zero]
    obtain ⟨b,hb⟩ := hNative c hc
    let y := (abelianCechCoordinates F witnessNewtonMaximalOpens 0).symm b
    refine ⟨y,?_⟩
    change K.d 0 1 y = x
    apply (abelianCechCoordinates F witnessNewtonMaximalOpens 1).injective
    rw [abelianCechCoordinates_d,AddEquiv.apply_symm_apply,hb]
  exact hExact.isZero_homology.of_iso
    (witnessNewtonCechComparison (RayHeight.witnessToricCoefficientModule k) 0).symm

theorem witnessToricZeroPoleCoefficient_H1_zero (k : Fin 6) :
    IsZero ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology witnessNewtonScheme) 1).obj
      ((SheafOfModules.toSheaf witnessNewtonScheme.ringCatSheaf).obj (zeroPoleCoefficient k))) :=
  witnessToricCoefficient_H1_zero_of_native_exact (zeroPoleHeight k) (zeroPole_nativeCech_H1_exact k)

#print axioms witnessToricZeroPoleCoefficient_H1_zero

end
end Mumford.Cubic.Toric
