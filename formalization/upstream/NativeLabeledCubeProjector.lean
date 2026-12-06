import MumfordUpstream.NativeLabeledCubeSubmodule
import MumfordUpstream.NativeDistinctTriple
import MumfordUpstream.NativeCubicExteriorAlternation

/-! # The rational equal-quadratic and distinct-cubic embedding projections -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.GeometricCorrespondences
open Mumford.QuaternionHodgeStructure (nativeCubeAverage)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable (B R : AbelianVariety)

private abbrev A := auxiliaryFactor B R
private abbrev P := (auxiliaryProduct B R).variety
private abbrev V := (P B R).rationalCohomology 5

/-- The three positions on which the sextic field acts. -/
def sixfoldPositions : Finset (Fin 5) := {0, 1, 2}

theorem mem_sixfoldPositions (i : Fin 3) : i.castAdd 2 ∈ sixfoldPositions := by
  fin_cases i <;> decide

private theorem castAdd_ne (i j : Fin 3) (h : i ≠ j) :
    (⟨i.castAdd 2, mem_sixfoldPositions i⟩ : sixfoldPositions) ≠
      ⟨j.castAdd 2, mem_sixfoldPositions j⟩ := by
  intro he
  exact h (Fin.ext (congrArg (fun p : sixfoldPositions => (p.val : ℕ)) he))

private theorem baseChange_compose_masks {U : Type*} [AddCommGroup U] [Module ℚ U]
    {ι : Type*} (L : List ι) (M : ι → Module.End ℚ U) (Q D : Module.End ℚ U)
    (a : ι → Prop) [DecidablePred a] (c : Prop) [Decidable c]
    (x : ℂ ⊗[ℚ] U)
    (hM : ∀ i, (M i).baseChange ℂ x = if a i then x else 0)
    (hQ : Q.baseChange ℂ x = if c then x else 0) :
    (D.comp (Q.comp (L.foldr (fun i T => (M i).comp T) LinearMap.id))).baseChange ℂ x =
      if (∀ i ∈ L, a i) ∧ c then D.baseChange ℂ x else 0 := by
  classical
  have hL (l : List ι) :
      ((l.foldr (fun i T => (M i).comp T) LinearMap.id : Module.End ℚ U).baseChange ℂ) x =
        if ∀ i ∈ l, a i then x else 0 := by
    induction l with
    | nil =>
      have hn : ∀ i ∈ ([] : List ι), a i := by
        intro i hi
        cases hi
      rw [if_pos hn, List.foldr_nil, LinearMap.baseChange_id, LinearMap.id_apply]
    | cons i l ih =>
      rw [List.foldr_cons, LinearMap.baseChange_comp, LinearMap.comp_apply, ih]
      have he : (∀ j ∈ i :: l, a j) ↔ a i ∧ ∀ j ∈ l, a j := List.forall_mem_cons
      by_cases hl : ∀ i ∈ l, a i
      · rw [if_pos hl, hM]
        by_cases hi : a i
        · rw [if_pos hi, if_pos (he.mpr ⟨hi,hl⟩)]
        · rw [if_neg hi, if_neg (fun hv => hi (he.mp hv).1)]
      · rw [if_neg hl, map_zero, if_neg (fun hv => hl (he.mp hv).2)]
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, hL]
  by_cases h : ∀ i ∈ L, a i
  · rw [if_pos h, hQ]
    by_cases hc : c
    · rw [if_pos hc, if_pos ⟨h,hc⟩]
    · rw [if_neg hc, map_zero, if_neg (fun hv => hc hv.2)]
  · rw [if_neg h, map_zero, map_zero, if_neg (fun hv => h hv.1)]

open Classical in
/-- The normalized source is selected by four coincident quadratic labels,
three distinct sextic labels, and the geometric exterior cube. The
action is computed on all native Künneth words of embedding eigenvectors. -/
theorem exists_native_labeled_cube_projector {K E : Type*}
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (ρ : ∀ i : Fin 5, K →ₐ[ℚ] RationalGroupEnd (A B R i))
    (θ : ∀ i ∈ sixfoldPositions, E →ₐ[ℚ] RationalGroupEnd (A B R i))
    (n : ℕ) (hn : 5 + n = 2 * (P B R).complexDimension) :
    ∃ D : Module.End ℚ (V B R),
      ∀ (σ : Fin 5 → K →ₐ[ℚ] ℂ) (τ : Fin 5 → E →ₐ[ℚ] ℂ)
        (v : ∀ i : Fin 5, ℂ ⊗[ℚ] (A B R i).variety.rationalCohomology 1),
        (∀ i x, (MulOpposite.unop (rationalGroupEndH1 (A B R i) (ρ i x))).baseChange ℂ (v i) =
          σ i x • v i) →
        (∀ i hi x, (MulOpposite.unop (rationalGroupEndH1 (A B R i) (θ i hi x))).baseChange ℂ (v i) =
          τ i x • v i) →
        D.baseChange ℂ (nativeH1ProductClass ℂ 4 (A B R) v) =
          if (∀ i : Fin 4, σ i.castSucc = σ (Fin.last 4)) ∧
            Function.Injective (fun i : Fin 3 => τ (i.castAdd 2)) then
            (nativeCubeAverage B R).baseChange ℂ (nativeH1ProductClass ℂ 4 (A B R) v) else 0 := by
  classical
  let S := sixfoldPositions
  let c (i : Fin 3) : S := ⟨i.castAdd 2, mem_sixfoldPositions i⟩
  choose Z hZ using fun i : Fin 4 =>
    exists_traceDual_coincident_label_cycle 4 (A B R) (Module.finBasis ℚ K) ρ
      i.castSucc (Fin.last 4) (Fin.castSucc_ne_last i) n hn
  obtain ⟨Z', hZ'⟩ := exists_three_distinct_label_cycle 4 (A B R) (Module.finBasis ℚ E) S θ
    (c 0) (c 1) (c 2) (castAdd_ne 0 1 (by decide)) (castAdd_ne 0 2 (by decide))
    (castAdd_ne 1 2 (by decide)) n hn
  let X := (finiteProduct 4 (A B R)).variety
  let Q : Module.End ℚ (X.rationalCohomology (4 + 1)) :=
    rationalGradedCycleAction (nativeProductFst X X) (nativeProductSnd X X) X.complexDimension
      (4 + 1) (4 + 1) n (by
        have hh : 4 + 1 + n = 2 * X.complexDimension := hn
        rw [nativeProduct_dim]
        omega) (show 4 + 1 + n = 2 * X.complexDimension from hn) Z'
  let N := endocycleActionLinear (P B R) 5 n hn
  let M (i : Fin 4) := N (Z i)
  let D := (nativeCubeAverage B R).comp (Q.comp
    ((List.finRange 4).foldr (fun i T => (M i).comp T) LinearMap.id))
  refine ⟨D, ?_⟩
  intro σ τ v hv hv'
  let w := nativeH1ProductClass ℂ 4 (A B R) v
  have hC (i : Fin 4) : (M i).baseChange ℂ w =
      if σ i.castSucc = σ (Fin.last 4) then w else 0 := hZ i ℂ σ v hv
  have hD : Q.baseChange ℂ w =
      if Function.Injective (fun i : Fin 3 => τ (i.castAdd 2)) then w else 0 := by
    have hh := hZ' ℂ τ v hv'
    have hc (i : Fin 3) : (![c 0, c 1, c 2] i : Fin 5) = i.castAdd 2 := by
      fin_cases i <;> rfl
    have hl : (fun i : Fin 3 => τ (![c 0, c 1, c 2] i)) = fun i => τ (i.castAdd 2) :=
      funext fun i => congrArg τ (hc i)
    simp only [hl] at hh
    exact hh
  have ht := baseChange_compose_masks (List.finRange 4) M Q (nativeCubeAverage B R)
    (fun i => σ i.castSucc = σ (Fin.last 4)) (Function.Injective (fun i : Fin 3 => τ (i.castAdd 2))) w hC hD
  simp only [List.mem_finRange, true_implies] at ht
  exact ht

#print axioms exists_native_labeled_cube_projector

end

end Mumford.AbelianProducts
