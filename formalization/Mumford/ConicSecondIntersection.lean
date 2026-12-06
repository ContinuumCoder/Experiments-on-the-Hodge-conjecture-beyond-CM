import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Ring

/-! The polynomial second-intersection formula for a conic can be
specialized to any point of a smooth ternary conic. At the chosen
isotropic point one uses a tangent direction. -/

namespace Mumford

open Set LinearMap
open scoped BigOperators

noncomputable section

/-- A second point of the conic, obtained by eliminating the known
isotropic point from the quadratic equation on a secant line. -/
def conicSecondIntersection {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) (p w : V) : V :=
  B w w • p - (B p w + B w p) • w

theorem conicSecondIntersection_isotropic {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) (p w : V) (hp : B p p = 0) :
    B (conicSecondIntersection B p w) (conicSecondIntersection B p w) = 0 := by
  simp only [conicSecondIntersection,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,hp,mul_zero,zero_sub]
  ring

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

omit [CharZero k] in
private theorem totallyIsotropic_finrank_le_one {B : LinearMap.BilinForm k V} (hB : B.Nondegenerate)
    (hDim : Module.finrank k V = 3) (W : Submodule k V) (hW : W ≤ B.orthogonal W) :
    Module.finrank k W ≤ 1 := by
  have h := Submodule.finrank_mono hW
  rw [LinearMap.BilinForm.finrank_orthogonal hB,hDim] at h
  omega

omit [CharZero k] in
private theorem isotropic_mem_span_of_orthogonal {B : LinearMap.BilinForm k V} (hB : B.Nondegenerate)
    (hSym : ∀ x y, B x y = B y x) (hDim : Module.finrank k V = 3)
    {p y : V} (hp : p ≠ 0) (hP : B p p = 0) (hY : B y y = 0) (hPY : B p y = 0) :
    y ∈ k ∙ p := by
  let W := (k ∙ p) ⊔ (k ∙ y)
  have hYP : B y p = 0 := (hSym _ _).trans hPY
  have hW : W ≤ B.orthogonal W := by
    intro x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨l,rfl⟩ := Submodule.mem_span_singleton.mp hc
    obtain ⟨m,rfl⟩ := Submodule.mem_span_singleton.mp hd
    simp [hP,hY,hPY,hYP]
  by_contra hn
  have hyW : y ∈ W := (show (k ∙ y) ≤ W from le_sup_right) (Submodule.mem_span_singleton_self y)
  have hS : (k ∙ p) < W :=
    lt_of_le_of_ne le_sup_left (fun he => hn (he.symm ▸ hyW))
  have hL := Submodule.finrank_lt_finrank_of_lt hS
  rw [finrank_span_singleton hp] at hL
  exact (not_lt_of_ge (totallyIsotropic_finrank_le_one hB hDim W hW)) hL

private theorem exists_anisotropic_in_orthogonal {B : LinearMap.BilinForm k V} (hB : B.Nondegenerate)
    (hSym : ∀ x y, B x y = B y x) (hDim : Module.finrank k V = 3)
    {p : V} (hp : p ≠ 0) :
    ∃ w : V, B p w = 0 ∧ B w w ≠ 0 := by
  let W := B.orthogonal (k ∙ p)
  have hW₂ : Module.finrank k W = 2 := by
    rw [LinearMap.BilinForm.finrank_orthogonal hB,hDim,finrank_span_singleton hp]
  by_contra hn
  have hIso (x : V) (hx : x ∈ W) : B x x = 0 :=
    by_contra fun h => hn ⟨x,(LinearMap.BilinForm.mem_orthogonal_iff.mp hx) p (Submodule.mem_span_singleton_self p),h⟩
  have hWW : W ≤ B.orthogonal W := by
    intro x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    have h := hIso (x+y) (W.add_mem hx hy)
    simp only [map_add,LinearMap.add_apply,hIso x hx,hIso y hy,zero_add,add_zero,hSym x y] at h
    rw [← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have h := totallyIsotropic_finrank_le_one hB hDim W hWW
  omega

/-- For any two points on a smooth ternary conic the polynomial
second-intersection formula can be made to return the second point.
The first point may coincide with it. -/
theorem exists_conicSecondIntersection_eq_smul
    {B : LinearMap.BilinForm k V} (hB : B.Nondegenerate) (hSym : ∀ x y, B x y = B y x)
    (hDim : Module.finrank k V = 3) {p y : V} (hp : p ≠ 0) (hy : y ≠ 0)
    (hP : B p p = 0) (hY : B y y = 0) :
    ∃ (w : V) (a : k), a ≠ 0 ∧ conicSecondIntersection B p w = a • y := by
  by_cases h : B p y = 0
  · obtain ⟨w,hw,hw'⟩ := exists_anisotropic_in_orthogonal hB hSym hDim hp
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (isotropic_mem_span_of_orthogonal hB hSym hDim hp hP hY h)
    have hb' : b ≠ 0 := by
      intro h0
      apply hy
      rw [← hb,h0,zero_smul]
    refine ⟨w,B w w / b,div_ne_zero hw' hb',?_⟩
    simp only [conicSecondIntersection,hw,(hSym w p).trans hw,add_zero,zero_smul,sub_zero,← hb,
      smul_smul,div_mul_cancel₀ _ hb']
  · have ha : -(B p y + B y p) ≠ 0 := by
      rw [hSym y p,← two_mul]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero h)
    exact ⟨y,-(B p y + B y p),ha,by simp only [conicSecondIntersection,hY,zero_smul,zero_sub,neg_smul]⟩

#print axioms conicSecondIntersection_isotropic
#print axioms exists_conicSecondIntersection_eq_smul

end
end Mumford
