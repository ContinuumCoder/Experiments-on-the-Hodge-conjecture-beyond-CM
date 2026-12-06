import MumfordUpstream.CechTupleContraction
import OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

/-! The actual rows of the finite closed-strata Čech resolution are
locally constant functions on intersections. Local exactness is proved
by solving a tuple problem at the point and shrinking the neighborhood. -/

namespace Mumford.ClosedCechLocalSections

open TopologicalSpace Set
open scoped BigOperators
open Mumford.CechTupleContraction

noncomputable section

variable {X I : Type} [TopologicalSpace X]
variable (Z : I → Set X)

def intersection {n : ℕ} (t : Fin n → I) : Set X := ⋂ k, Z (t k)

abbrev Sections (U : Opens X) (n : ℕ) :=
  (t : Fin n → I) → LocallyConstant ↥((U : Set X) ∩ intersection Z t) ℂ

private def evaluate {A : Type} [TopologicalSpace A] (a : A) :
    LocallyConstant A ℂ →ₗ[ℂ] ℂ where
  toFun f := f a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_apply {A J : Type} [TopologicalSpace A] (s : Finset J)
    (f : J → LocallyConstant A ℂ) (a : A) :
    (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := map_sum (evaluate a) f s

@[simp] theorem zsmul_apply {A : Type} [TopologicalSpace A]
    (c : ℤ) (f : LocallyConstant A ℂ) (a : A) : (c • f) a = c • f a := rfl

@[simp] theorem comap_apply {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (g : C(A,B)) (f : LocallyConstant B ℂ) (a : A) : (f.comap g) a = f (g a) := rfl

private def inclusion {A B : Set X} (h : A ⊆ B) : C(A,B) :=
  ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩

def restrict {U V : Opens X} (h : V ≤ U) {n : ℕ} (f : Sections Z U n) : Sections Z V n :=
  fun t => (f t).comap (inclusion (A := (V : Set X) ∩ intersection Z t)
    (B := (U : Set X) ∩ intersection Z t) (fun _ hy => ⟨h hy.1, hy.2⟩))

def δ {U : Opens X} (n : ℕ) (f : Sections Z U n) : Sections Z U (n + 1) :=
  fun t => ∑ k : Fin (n + 1), (-1 : ℤ) ^ k.val •
    (f (t ∘ k.succAbove)).comap (inclusion (A := (U : Set X) ∩ intersection Z t)
      (B := (U : Set X) ∩ intersection Z (t ∘ k.succAbove)) (fun _ hx =>
      ⟨hx.1, mem_iInter.mpr fun j => mem_iInter.mp hx.2 (k.succAbove j)⟩))

theorem restrict_δ {U V : Opens X} (h : V ≤ U) (n : ℕ) (f : Sections Z U n) :
    restrict Z h (δ Z n f) = δ Z n (restrict Z h f) := by
  funext t
  apply LocallyConstant.ext
  intro y
  simp only [restrict, δ, comap_apply, sum_apply, zsmul_apply]
  rfl

open Classical in
def atPoint {U : Opens X} {x : X} (hx : x ∈ U) {n : ℕ}
    (f : Sections Z U n) (t : Fin n → {i // x ∈ Z i}) : ℂ :=
  f (Subtype.val ∘ t) ⟨x,hx,mem_iInter.mpr fun j => (t j).property⟩

theorem atPoint_δ {U : Opens X} {x : X} (hx : x ∈ U) (n : ℕ) (f : Sections Z U n) :
    atPoint Z hx (δ Z n f) = differential (R := ℂ) n (atPoint Z hx f) := by
  funext t
  simp only [atPoint, δ, sum_apply, zsmul_apply, comap_apply]
  rfl

open Classical in
def ofPoint {U : Opens X} {x : X} {n : ℕ}
    (a : (Fin n → {i // x ∈ Z i}) → ℂ) : Sections Z U n :=
  fun t => LocallyConstant.const _
    (if h : x ∈ intersection Z t then a (fun j => ⟨t j, mem_iInter.mp h j⟩) else 0)

theorem atPoint_ofPoint {U : Opens X} {x : X} (hx : x ∈ U) {n : ℕ}
    (a : (Fin n → {i // x ∈ Z i}) → ℂ) :
    atPoint Z hx (ofPoint (U := U) Z a) = a := by
  classical
  funext t
  have ht : x ∈ intersection Z (Subtype.val ∘ t) :=
    mem_iInter.mpr fun j => (t j).property
  change (if h : x ∈ intersection Z (Subtype.val ∘ t)
    then a (fun j => ⟨(t j).val,mem_iInter.mp h j⟩) else 0) = a t
  rw [dite_eq_left ht]

theorem atPoint_sub {U : Opens X} {x : X} (hx : x ∈ U) {n : ℕ}
    (f g : Sections Z U n) :
    atPoint Z hx (f - g) = atPoint Z hx f - atPoint Z hx g := rfl

theorem atPoint_zero {U : Opens X} {x : X} (hx : x ∈ U) (n : ℕ) :
    atPoint Z hx (0 : Sections Z U n) = 0 := rfl

theorem δ_squared {U : Opens X} (n : ℕ) (f : Sections Z U n) :
    δ Z (n + 1) (δ Z n f) = 0 := by
  funext t
  apply LocallyConstant.ext
  intro y
  let t' : Fin (n + 2) → {i // y.val ∈ Z i} :=
    fun j => ⟨t j, mem_iInter.mp y.property.2 j⟩
  have hz := differential_squared (R := ℂ) n (atPoint Z y.property.1 f)
  rw [← atPoint_δ, ← atPoint_δ] at hz
  exact congrFun hz t'

theorem restrict_sub {U V : Opens X} (h : V ≤ U) {n : ℕ} (f g : Sections Z U n) :
    restrict Z h (f - g) = restrict Z h f - restrict Z h g := rfl

variable [Finite I]

/-- A tuple section with zero value at the point on every containing
stratum vanishes on a common open neighborhood of the point. -/
theorem exists_restrict_eq_zero_of_atPoint_eq_zero
    (hZ : ∀ i, IsClosed (Z i)) {U : Opens X} {x : X} (hx : x ∈ U) {n : ℕ}
    (f : Sections Z U n) (hf : atPoint Z hx f = 0) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ restrict Z h f = 0 := by
  classical
  have hstratum (t : Fin n → I) :
      ∃ V : Opens X, x ∈ V ∧
        ∀ y : ↥((U : Set X) ∩ intersection Z t), y.val ∈ V → f t y = 0 := by
    by_cases ht : x ∈ intersection Z t
    · let t' : Fin n → {i // x ∈ Z i} := fun i => ⟨t i, mem_iInter.mp ht i⟩
      have hxt : f t ⟨x,hx,ht⟩ = 0 := congrFun hf t'
      have hO := (f t).isLocallyConstant.isOpen_fiber 0
      obtain ⟨W, hW, hW_eq⟩ := isOpen_induced_iff.mp hO
      refine ⟨⟨W,hW⟩, ?_, ?_⟩
      · change (⟨x,hx,ht⟩ : ↥((U : Set X) ∩ intersection Z t)) ∈ Subtype.val ⁻¹' W
        rw [hW_eq]
        exact hxt
      · intro y hy
        have hm : y ∈ Subtype.val ⁻¹' W := hy
        rwa [hW_eq] at hm
    · have htClosed : IsClosed (intersection Z t) := isClosed_iInter fun j => hZ (t j)
      refine ⟨⟨(intersection Z t)ᶜ, htClosed.isOpen_compl⟩, ht, ?_⟩
      exact fun y hy => (hy y.property.2).elim
  choose V hxV hV using hstratum
  let W : Opens X := ⟨⋂ t, (V t : Set X), isOpen_iInter_of_finite fun t => (V t).isOpen⟩
  let V₀ := U ⊓ W
  have hle : V₀ ≤ U := inf_le_left
  refine ⟨V₀, hle, ⟨hx, mem_iInter.mpr hxV⟩, ?_⟩
  funext t
  apply LocallyConstant.ext
  intro y
  exact hV t ⟨y.val, hle y.property.1, y.property.2⟩ (mem_iInter.mp y.property.1.2 t)

/-- Every closed tuple cocycle admits a primitive near each covered point. -/
theorem exists_local_primitive
    (hZ : ∀ i, IsClosed (Z i)) {U : Opens X} {x : X} (hx : x ∈ U)
    (i : I) (hi : x ∈ Z i) (n : ℕ) (f : Sections Z U (n + 1))
    (hf : δ Z (n + 1) f = 0) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      ∃ a : Sections Z V n, δ Z n a = restrict Z h f := by
  have hf' : differential (R := ℂ) (n + 1) (atPoint Z hx f) = 0 := by
    rw [← atPoint_δ, hf, atPoint_zero]
  let a := prepend (R := ℂ) (⟨i,hi⟩ : {i // x ∈ Z i}) n (atPoint Z hx f)
  let b := ofPoint (U := U) Z a
  have hb : atPoint Z hx (f - δ Z n b) = 0 := by
    rw [atPoint_sub, atPoint_δ, atPoint_ofPoint, exact_at_positive_length _ _ _ hf', sub_self]
  obtain ⟨V,hVU,hxV,hV⟩ := exists_restrict_eq_zero_of_atPoint_eq_zero Z hZ hx _ hb
  rw [restrict_sub, restrict_δ, sub_eq_zero] at hV
  exact ⟨V,hVU,hxV,restrict Z hVU b,hV.symm⟩

#print axioms exists_local_primitive

end
end Mumford.ClosedCechLocalSections
