import MumfordUpstream.WeightOneFaithfulness
import MumfordUpstream.AbelianProducts
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.Transport
import OAI.AlgebraicTopology.DeRham.Comparison.ProjectiveHodgeNaturality

/-! The direct sum comparison for the first cohomology of an actual
abelian product, as used for the Jacobians in Section 2. -/

namespace Mumford.AbelianH1Product

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic.Maps.IntrinsicLinearMaps
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open Mumford.AbelianProducts (finiteProduct factorProjection)
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1

private abbrev p₁ (A B : AbelianVariety) : (abelianProduct A B).toOver ⟶ A.toOver := fst A.toOver B.toOver
private abbrev p₂ (A B : AbelianVariety) : (abelianProduct A B).toOver ⟶ B.toOver := snd A.toOver B.toOver

private instance (A B : AbelianVariety) : IsMonHom (p₁ A B) :=
  inferInstanceAs (IsMonHom (fst A.toOver B.toOver))

private instance (A B : AbelianVariety) : IsMonHom (p₂ A B) :=
  inferInstanceAs (IsMonHom (snd A.toOver B.toOver))

def axis₁ (A B : AbelianVariety) : A.toOver ⟶ (abelianProduct A B).toOver := lift (𝟙 A.toOver) 1
def axis₂ (A B : AbelianVariety) : B.toOver ⟶ (abelianProduct A B).toOver := lift 1 (𝟙 B.toOver)

private instance (A B : AbelianVariety) : IsMonHom (axis₁ A B) := by
  change IsMonHom (lift (𝟙 A.toOver) (1 : A.toOver ⟶ B.toOver))
  infer_instance

private instance (A B : AbelianVariety) : IsMonHom (axis₂ A B) := by
  change IsMonHom (lift (1 : B.toOver ⟶ A.toOver) (𝟙 B.toOver))
  infer_instance

private theorem axis₁_first (A B : AbelianVariety) : axis₁ A B ≫ p₁ A B = 𝟙 A.toOver := lift_fst _ _
private theorem axis₁_second (A B : AbelianVariety) : axis₁ A B ≫ p₂ A B = 1 := lift_snd _ _
private theorem axis₂_first (A B : AbelianVariety) : axis₂ A B ≫ p₁ A B = 1 := lift_fst _ _
private theorem axis₂_second (A B : AbelianVariety) : axis₂ A B ≫ p₂ A B = 𝟙 B.toOver := lift_snd _ _

private theorem h1Pullback_trivial (A B : AbelianVariety) :
    AbelianVariety.h1Pullback (1 : A.toOver ⟶ B.toOver) = 0 := by
  simpa only [pow_zero, zero_nsmul] using h1Pullback_pointwisePow (1 : A.toOver ⟶ B.toOver) 0

private theorem axes_sum_id (A B : AbelianVariety) :
    (p₁ A B ≫ axis₁ A B) * (p₂ A B ≫ axis₂ A B) = 𝟙 (abelianProduct A B).toOver := by
  apply CartesianMonoidalCategory.hom_ext
  · change ((p₁ A B ≫ axis₁ A B) * (p₂ A B ≫ axis₂ A B)) ≫ p₁ A B = 𝟙 _ ≫ p₁ A B
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, axis₁_first, axis₂_first,
      Category.comp_id, MonObj.comp_one, mul_one, Category.id_comp]
  · change ((p₁ A B ≫ axis₁ A B) * (p₂ A B ≫ axis₂ A B)) ≫ p₂ A B = 𝟙 _ ≫ p₂ A B
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, axis₁_second, axis₂_second,
      Category.comp_id, MonObj.comp_one, one_mul, Category.id_comp]

private theorem h1_product_decomposition (A B : AbelianVariety) :
      (AbelianVariety.h1Pullback (p₁ A B)).comp (AbelianVariety.h1Pullback (axis₁ A B)) +
        (AbelianVariety.h1Pullback (p₂ A B)).comp (AbelianVariety.h1Pullback (axis₂ A B)) = LinearMap.id := by
  have h := congrArg AbelianVariety.h1Pullback (axes_sum_id A B)
  rw [h1Pullback_pointwiseMul, h1Pullback_comp, h1Pullback_comp, h1Pullback_id] at h
  exact h

/-- Pullbacks along the two product projections and the two axes are inverse
linear isomorphisms on first cohomology. -/
def productH1Equiv (A B : AbelianVariety) : H1 (abelianProduct A B) ≃ₗ[ℚ] H1 A × H1 B :=
  LinearEquiv.ofLinearMap ((AbelianVariety.h1Pullback (axis₁ A B)).prod (AbelianVariety.h1Pullback (axis₂ A B)))
    ((AbelianVariety.h1Pullback (p₁ A B)).coprod (AbelianVariety.h1Pullback (p₂ A B)))
    (by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · have h₁ : (AbelianVariety.h1Pullback (axis₁ A B)).comp (AbelianVariety.h1Pullback (p₁ A B)) = LinearMap.id := by
          rw [← h1Pullback_comp, axis₁_first, h1Pullback_id]
        have h₂ : (AbelianVariety.h1Pullback (axis₁ A B)).comp (AbelianVariety.h1Pullback (p₂ A B)) = 0 := by
          rw [← h1Pullback_comp, axis₁_second, h1Pullback_trivial]
        change AbelianVariety.h1Pullback (axis₁ A B)
          (AbelianVariety.h1Pullback (p₁ A B) x.1 + AbelianVariety.h1Pullback (p₂ A B) x.2) = x.1
        rw [map_add]
        exact (congrArg₂ (· + ·) (LinearMap.congr_fun h₁ x.1) (LinearMap.congr_fun h₂ x.2)).trans (add_zero _)
      · have h₁ : (AbelianVariety.h1Pullback (axis₂ A B)).comp (AbelianVariety.h1Pullback (p₁ A B)) = 0 := by
          rw [← h1Pullback_comp, axis₂_first, h1Pullback_trivial]
        have h₂ : (AbelianVariety.h1Pullback (axis₂ A B)).comp (AbelianVariety.h1Pullback (p₂ A B)) = LinearMap.id := by
          rw [← h1Pullback_comp, axis₂_second, h1Pullback_id]
        change AbelianVariety.h1Pullback (axis₂ A B)
          (AbelianVariety.h1Pullback (p₁ A B) x.1 + AbelianVariety.h1Pullback (p₂ A B) x.2) = x.2
        rw [map_add]
        exact (congrArg₂ (· + ·) (LinearMap.congr_fun h₁ x.1) (LinearMap.congr_fun h₂ x.2)).trans (zero_add _))
    (by
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (h1_product_decomposition A B) x)

private theorem complexification_pullback {A B : AbelianVariety} (f : A.toOver ⟶ B.toOver)
    (x : Complexification (H1 B)) :
    A.h1ScalarExtension ((AbelianVariety.h1Pullback f).baseChange ℂ x) =
      A.variety.complexBettiPullback f 1 (B.h1ScalarExtension x) :=
  HodgeConjecture.DegreeTwo.Transport.Constructions.complexification_pullback
    (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map f) 1 x

/-- Algebraic pullback preserves both actual degree-one Hodge types. -/
theorem h1Pullback_preserves_types {A B : AbelianVariety} (f : A.toOver ⟶ B.toOver) :
    (∀ x ∈ B.h1Holomorphic, (AbelianVariety.h1Pullback f).baseChange ℂ x ∈ A.h1Holomorphic) ∧
    (∀ x ∈ B.h1Antiholomorphic, (AbelianVariety.h1Pullback f).baseChange ℂ x ∈ A.h1Antiholomorphic) := by
  constructor
  · intro x hx
    change A.h1ScalarExtension ((AbelianVariety.h1Pullback f).baseChange ℂ x) ∈ A.variety.pureBettiSubspace 1 0
    rw [complexification_pullback]
    exact A.variety.complexBettiPullback_mem_pureBettiSubspace f 1 0 hx
  · intro x hx
    change A.h1ScalarExtension ((AbelianVariety.h1Pullback f).baseChange ℂ x) ∈ A.variety.pureBettiSubspace 0 1
    rw [complexification_pullback]
    exact A.variety.complexBettiPullback_mem_pureBettiSubspace f 0 1 hx

private theorem h1ComplexProduct_decompose (A B : AbelianVariety)
    (x : Complexification (H1 (abelianProduct A B))) :
    (AbelianVariety.h1Pullback (p₁ A B)).baseChange ℂ ((AbelianVariety.h1Pullback (axis₁ A B)).baseChange ℂ x) +
      (AbelianVariety.h1Pullback (p₂ A B)).baseChange ℂ ((AbelianVariety.h1Pullback (axis₂ A B)).baseChange ℂ x) = x := by
  have h := congrArg (LinearMap.baseChange ℂ) (h1_product_decomposition A B)
  rw [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
  exact LinearMap.congr_fun h x

/-- The two projections through the axes also detect exactly the Hodge type. -/
theorem productH1Equiv_hodge_types (A B : AbelianVariety) (x : Complexification (H1 (abelianProduct A B))) :
    (x ∈ (abelianProduct A B).h1Holomorphic ↔
      (AbelianVariety.h1Pullback (axis₁ A B)).baseChange ℂ x ∈ A.h1Holomorphic ∧
        (AbelianVariety.h1Pullback (axis₂ A B)).baseChange ℂ x ∈ B.h1Holomorphic) ∧
    (x ∈ (abelianProduct A B).h1Antiholomorphic ↔
      (AbelianVariety.h1Pullback (axis₁ A B)).baseChange ℂ x ∈ A.h1Antiholomorphic ∧
        (AbelianVariety.h1Pullback (axis₂ A B)).baseChange ℂ x ∈ B.h1Antiholomorphic) := by
  constructor
  · refine ⟨fun hx => ⟨(h1Pullback_preserves_types (axis₁ A B)).1 x hx,
      (h1Pullback_preserves_types (axis₂ A B)).1 x hx⟩, ?_⟩
    rintro ⟨hx, hy⟩
    rw [← h1ComplexProduct_decompose A B x]
    exact (abelianProduct A B).h1Holomorphic.add_mem ((h1Pullback_preserves_types (p₁ A B)).1 _ hx)
      ((h1Pullback_preserves_types (p₂ A B)).1 _ hy)
  · refine ⟨fun hx => ⟨(h1Pullback_preserves_types (axis₁ A B)).2 x hx,
      (h1Pullback_preserves_types (axis₂ A B)).2 x hx⟩, ?_⟩
    rintro ⟨hx, hy⟩
    rw [← h1ComplexProduct_decompose A B x]
    exact (abelianProduct A B).h1Antiholomorphic.add_mem ((h1Pullback_preserves_types (p₁ A B)).2 _ hx)
      ((h1Pullback_preserves_types (p₂ A B)).2 _ hy)

private def consLinearEquiv {n : ℕ} (V : Fin (n + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] :
    (V 0 × (∀ i : Fin n, V i.succ)) ≃ₗ[ℚ] (∀ i, V i) where
  toFun a := Fin.cons a.1 a.2
  invFun a := (a 0, fun i => a i.succ)
  left_inv _ := rfl
  right_inv a := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  map_add' a b := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  map_smul' c a := by funext i; exact Fin.cases rfl (fun _ => rfl) i

private def singleLinearEquiv (V : Fin 1 → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] : V 0 ≃ₗ[ℚ] (∀ i, V i) where
  toFun a := Fin.cases a (fun i => i.elim0)
  invFun a := a 0
  left_inv _ := rfl
  right_inv a := by funext i; exact Fin.cases rfl (fun j => j.elim0) i
  map_add' a b := by funext i; exact Fin.cases rfl (fun j => j.elim0) i
  map_smul' c a := by funext i; exact Fin.cases rfl (fun j => j.elim0) i

/-- The first cohomology of an actual finite nonempty abelian product,
recursed along the genuine product projections and axes. -/
def finiteProductH1Equiv : (n : ℕ) → (A : Fin (n + 1) → AbelianVariety) →
    H1 (finiteProduct n A) ≃ₗ[ℚ] (∀ i, H1 (A i))
  | 0, A => singleLinearEquiv fun i => H1 (A i)
  | n + 1, A =>
    (productH1Equiv (A 0) (finiteProduct n fun i => A i.succ)).trans
      (((LinearEquiv.refl ℚ (H1 (A 0))).prodCongr (finiteProductH1Equiv n fun i => A i.succ)).trans
        (consLinearEquiv fun i => H1 (A i)))

def componentH1 (n : ℕ) (A : Fin (n + 1) → AbelianVariety) (i : Fin (n + 1)) :
    H1 (finiteProduct n A) →ₗ[ℚ] H1 (A i) :=
  (LinearMap.proj i).comp (finiteProductH1Equiv n A).toLinearMap

private theorem componentH1_single (A : Fin 1 → AbelianVariety) : componentH1 0 A 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rfl

private theorem componentH1_head (n : ℕ) (A : Fin (n + 2) → AbelianVariety) :
    componentH1 (n + 1) A 0 = AbelianVariety.h1Pullback (axis₁ (A 0) (finiteProduct n fun i => A i.succ)) := rfl

private theorem componentH1_tail (n : ℕ) (A : Fin (n + 2) → AbelianVariety) (i : Fin (n + 1)) :
    componentH1 (n + 1) A i.succ = (componentH1 n (fun j => A j.succ) i).comp
      (AbelianVariety.h1Pullback (axis₂ (A 0) (finiteProduct n fun j => A j.succ))) := rfl

/-- Pullback from either factor of an actual abelian square is inclusion
of the corresponding degree-one Künneth summand. -/
theorem componentH1_square_projection (A : AbelianVariety) (i j : Fin 2) :
    (componentH1 1 (fun _ => A) i).comp (AbelianVariety.h1Pullback (factorProjection 1 (fun _ => A) j)) =
      if i = j then LinearMap.id else 0 := by
  classical
  fin_cases i <;> fin_cases j
  · change (AbelianVariety.h1Pullback (axis₁ A A)).comp (AbelianVariety.h1Pullback (p₁ A A)) = _
    rw [← h1Pullback_comp, axis₁_first, h1Pullback_id]
    simp
  · change (AbelianVariety.h1Pullback (axis₁ A A)).comp
      (AbelianVariety.h1Pullback (p₂ A A ≫ 𝟙 A.toOver)) = _
    rw [Category.comp_id, ← h1Pullback_comp, axis₁_second, h1Pullback_trivial]
    simp
  · change (AbelianVariety.h1Pullback (axis₂ A A)).comp (AbelianVariety.h1Pullback (p₁ A A)) = _
    rw [← h1Pullback_comp, axis₂_first, h1Pullback_trivial]
    simp
  · change (AbelianVariety.h1Pullback (axis₂ A A)).comp
      (AbelianVariety.h1Pullback (p₂ A A ≫ 𝟙 A.toOver)) = _
    rw [Category.comp_id, ← h1Pullback_comp, axis₂_second, h1Pullback_id]
    simp

/-- On the actual finite product, the Hodge types are tested on every axis. -/
theorem finiteProductH1Equiv_hodge_types : (n : ℕ) → (A : Fin (n + 1) → AbelianVariety) →
    ∀ x : Complexification (H1 (finiteProduct n A)),
    (x ∈ (finiteProduct n A).h1Holomorphic ↔
      ∀ i, (componentH1 n A i).baseChange ℂ x ∈ (A i).h1Holomorphic) ∧
    (x ∈ (finiteProduct n A).h1Antiholomorphic ↔
      ∀ i, (componentH1 n A i).baseChange ℂ x ∈ (A i).h1Antiholomorphic)
  | 0, A, x => by
    have h : (componentH1 0 A 0).baseChange ℂ x = x := by
      have h := congrArg (LinearMap.baseChange ℂ) (componentH1_single A)
      exact LinearMap.congr_fun (h.trans LinearMap.baseChange_id) x
    rw [Fin.forall_fin_one, Fin.forall_fin_one, h]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | n + 1, A, x => by
    let B := finiteProduct n fun j => A j.succ
    have h := productH1Equiv_hodge_types (A 0) B x
    have hB := finiteProductH1Equiv_hodge_types n (fun j => A j.succ)
      ((AbelianVariety.h1Pullback (axis₂ (A 0) B)).baseChange ℂ x)
    have h₀ : (componentH1 (n + 1) A 0).baseChange ℂ x =
        (AbelianVariety.h1Pullback (axis₁ (A 0) B)).baseChange ℂ x :=
      LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ) (componentH1_head n A)) x
    have hₛ (i : Fin (n + 1)) : (componentH1 (n + 1) A i.succ).baseChange ℂ x =
        (componentH1 n (fun j => A j.succ) i).baseChange ℂ
          ((AbelianVariety.h1Pullback (axis₂ (A 0) B)).baseChange ℂ x) := by
      have h := congrArg (LinearMap.baseChange ℂ) (componentH1_tail n A i)
      exact LinearMap.congr_fun (h.trans (LinearMap.baseChange_comp _ _)) x
    constructor
    · constructor
      · intro hx i
        obtain ⟨hfirst, htail⟩ := h.1.mp hx
        refine Fin.cases (h₀.symm ▸ hfirst) (fun j => (hₛ j).symm ▸ hB.1.mp htail j) i
      · intro hx
        exact h.1.mpr ⟨h₀ ▸ hx 0, hB.1.mpr fun j => hₛ j ▸ hx j.succ⟩
    · constructor
      · intro hx i
        obtain ⟨hfirst, htail⟩ := h.2.mp hx
        refine Fin.cases (h₀.symm ▸ hfirst) (fun j => (hₛ j).symm ▸ hB.2.mp htail j) i
      · intro hx
        exact h.2.mpr ⟨h₀ ▸ hx 0, hB.2.mpr fun j => hₛ j ▸ hx j.succ⟩

#print axioms productH1Equiv
#print axioms productH1Equiv_hodge_types
#print axioms finiteProductH1Equiv_hodge_types

end

end Mumford.AbelianH1Product
