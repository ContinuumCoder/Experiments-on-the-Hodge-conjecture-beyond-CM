import Mumford.GaussianQuotient
import Mathlib

/-!
# The degree of the Gaussian invariant field

Adjoining ordered roots of the cubic in the elementary symmetric coordinates
costs at most `3 * 2`. Adjoining the four covering coordinates costs at
most `4 ^ 4`. The original elliptic coordinates are recovered by dividing the
two invariant coordinates by powers of the product of the four roots.
-/

namespace Mumford.GaussianInvariantField

open IntermediateField Polynomial

noncomputable section

section Adjoining

variable {B L : Type*} [Field B] [Field L] [Algebra B L]

private def adjoinStep (A : IntermediateField B L) (x : L) : IntermediateField B L :=
  (IntermediateField.adjoin A {x}).restrictScalars B

private theorem le_adjoinStep (A : IntermediateField B L) (x : L) : A ≤ adjoinStep A x := by
  intro a ha
  exact (IntermediateField.adjoin A {x}).algebraMap_mem ⟨a, ha⟩

private theorem mem_adjoinStep (A : IntermediateField B L) (x : L) : x ∈ adjoinStep A x :=
  subset_adjoin A {x} rfl

private theorem degree_bound_adjoinStep (A : IntermediateField B L) [FiniteDimensional B A]
    (x : L) (p : A[X]) (hmonic : p.Monic) (hx : aeval x p = 0) {d : ℕ}
    (hdeg : p.natDegree ≤ d) :
    FiniteDimensional B (adjoinStep A x) ∧
      Module.finrank B (adjoinStep A x) ≤ Module.finrank B A * d := by
  let M := IntermediateField.adjoin A {x}
  have hx' : IsIntegral A x := ⟨p, hmonic, hx⟩
  let _ : FiniteDimensional A M := IntermediateField.adjoin.finiteDimensional hx'
  let _ : FiniteDimensional B M := FiniteDimensional.trans B A M
  let _ : Module.Free A M := Module.Free.of_divisionRing A M
  refine ⟨inferInstanceAs (FiniteDimensional B M), ?_⟩
  change Module.finrank B M ≤ _
  rw [← Module.finrank_mul_finrank B A M, IntermediateField.adjoin.finrank hx']
  exact Nat.mul_le_mul_left _ ((natDegree_le_of_dvd (minpoly.dvd A x hx) hmonic.ne_zero).trans hdeg)

private def adjoinList (A : IntermediateField B L) (xs : List L) : IntermediateField B L :=
  xs.foldl adjoinStep A

private theorem le_adjoinList (A : IntermediateField B L) (xs : List L) : A ≤ adjoinList A xs := by
  induction xs generalizing A with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_adjoinStep A x).trans (ih (adjoinStep A x))

private theorem mem_adjoinList (A : IntermediateField B L) {xs : List L} {x : L}
    (hx : x ∈ xs) : x ∈ adjoinList A xs := by
  induction xs generalizing A with
  | nil => simp at hx
  | cons y ys ih =>
    change x ∈ adjoinList (adjoinStep A y) ys
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_adjoinList _ _ (mem_adjoinStep A x)
    · exact ih _ hx

private theorem degree_bound_adjoinList (A : IntermediateField B L) [FiniteDimensional B A]
    (xs : List L) (hx : ∀ x ∈ xs, x ^ 4 ∈ A) :
    FiniteDimensional B (adjoinList A xs) ∧
      Module.finrank B (adjoinList A xs) ≤ Module.finrank B A * 4 ^ xs.length := by
  induction xs generalizing A with
  | nil => exact ⟨inferInstanceAs (FiniteDimensional B A), by
      simp only [adjoinList, List.foldl_nil, List.length_nil, pow_zero, mul_one]
      exact le_rfl⟩
  | cons x xs ih =>
    let a : A := ⟨x ^ 4, hx x (by simp)⟩
    let p : A[X] := X ^ 4 - C a
    have hp : p.Monic := monic_X_pow_sub_C a (by decide)
    have hroot : aeval x p = 0 := by simp [p, a]
    have hdeg : p.natDegree ≤ 4 := by dsimp only [p]; rw [natDegree_X_pow_sub_C]
    obtain ⟨hfin, hle⟩ := degree_bound_adjoinStep A x p hp hroot hdeg
    let _ : FiniteDimensional B (adjoinStep A x) := hfin
    obtain ⟨hfin', hle'⟩ := ih (adjoinStep A x) (fun y hy => le_adjoinStep A x (hx y (by simp [hy])))
    refine ⟨hfin', hle'.trans ?_⟩
    simpa only [List.length_cons, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right (4 ^ xs.length) hle

end Adjoining

section Degree

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

def cubicSum (t : Fin 3 → L) : L := t 0 + t 1 + t 2

def cubicPairSum (t : Fin 3 → L) : L := t 0 * t 1 + t 0 * t 2 + t 1 * t 2

def cubicProduct (t : Fin 3 → L) : L := t 0 * t 1 * t 2

def rootProduct (r : Fin 4 → L) : L := ∏ j, r j

def descendedX (r : Fin 4 → L) (x₀ : L) : L := rootProduct r ^ 2 * x₀

def descendedY (r : Fin 4 → L) (y₀ : L) : L := rootProduct r ^ 3 * y₀

/-- The five base or elliptic coordinates of the proposed invariant field, together with `s`. -/
def gaussianCoordinates (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L) : Set L :=
  {cubicSum t, cubicPairSum t, cubicProduct t, s, descendedX r x₀, descendedY r y₀}

def descendedField (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L) : IntermediateField F L :=
  IntermediateField.adjoin F (gaussianCoordinates t s r x₀ y₀)

/-- The named generators of the original product-curve function field. -/
def productCoordinates (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L) : Set L :=
  Set.range t ∪ Set.range r ∪ {s, x₀, y₀}

private theorem top_of_generation (D : IntermediateField F L) (E : IntermediateField D L)
    {S : Set L} (hS : IntermediateField.adjoin F S = ⊤) (h : S ⊆ E) : E = ⊤ := by
  have he : (⊤ : IntermediateField F L) ≤ E.restrictScalars F := by
    rw [← hS, adjoin_le_iff]
    exact h
  apply eq_top_iff.mpr
  intro a _
  exact he (show a ∈ (⊤ : IntermediateField F L) from trivial)

set_option synthInstance.maxHeartbeats 120000 in
/-- The degree bound uses the four specified equations of the Gaussian covers. -/
theorem degree_bound (p : Fin 8 → F) (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L)
    (hcurve : ∀ j : Fin 3, r j.castSucc ^ 4 = ∏ a, (t j - algebraMap F L (p a)))
    (helliptic : r 3 ^ 4 = s ^ 3 * (s - 1) ^ 3) (hr : ∀ j, r j ≠ 0)
    (hgen : IntermediateField.adjoin F (productCoordinates t s r x₀ y₀) = ⊤) :
    FiniteDimensional (descendedField (F := F) t s r x₀ y₀) L ∧
      Module.finrank (descendedField (F := F) t s r x₀ y₀) L ≤ 3 * 2 * 4 ^ 4 := by
  let D := descendedField (F := F) t s r x₀ y₀
  let a : D := ⟨cubicSum t, subset_adjoin F _ (by simp [gaussianCoordinates])⟩
  let b : D := ⟨cubicPairSum t, subset_adjoin F _ (by simp [gaussianCoordinates])⟩
  let c : D := ⟨cubicProduct t, subset_adjoin F _ (by simp [gaussianCoordinates])⟩
  let A : IntermediateField D L := ⊥
  let A₁ := adjoinStep A (t 0)
  let A₂ := adjoinStep A₁ (t 1)
  let E := adjoinList A₂ (List.ofFn r)
  let aA : A := algebraMap D A a
  let bA : A := algebraMap D A b
  let cA : A := algebraMap D A c
  let q₁ : A[X] := X ^ 3 - (C aA * X ^ 2 - C bA * X + C cA)
  have hm₁ : q₁.Monic := monic_X_pow_sub (by compute_degree!)
  have hd₁ : q₁.natDegree ≤ 3 := by dsimp only [q₁]; compute_degree!
  have hr₁ : aeval (t 0) q₁ = 0 := by
    simp only [q₁, map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C]
    change t 0 ^ 3 - (cubicSum t * t 0 ^ 2 - cubicPairSum t * t 0 + cubicProduct t) = 0
    unfold cubicSum cubicPairSum cubicProduct
    ring
  obtain ⟨hfin₁, hle₁⟩ := degree_bound_adjoinStep A (t 0) q₁ hm₁ hr₁ hd₁
  let _ : FiniteDimensional D A₁ := hfin₁
  let u₀ : A₁ := ⟨t 0, mem_adjoinStep A (t 0)⟩
  let a₁ : A₁ := algebraMap D A₁ a
  let b₁ : A₁ := algebraMap D A₁ b
  let q₂ : A₁[X] := X ^ 2 - (C (a₁ - u₀) * X - C (b₁ - u₀ * (a₁ - u₀)))
  have hm₂ : q₂.Monic := monic_X_pow_sub (by compute_degree!)
  have hd₂ : q₂.natDegree ≤ 2 := by dsimp only [q₂]; compute_degree!
  have hr₂ : aeval (t 1) q₂ = 0 := by
    simp only [q₂, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    change t 1 ^ 2 - ((cubicSum t - t 0) * t 1 - (cubicPairSum t - t 0 * (cubicSum t - t 0))) = 0
    unfold cubicSum cubicPairSum
    ring
  obtain ⟨hfin₂, hle₂⟩ := degree_bound_adjoinStep A₁ (t 1) q₂ hm₂ hr₂ hd₂
  let _ : FiniteDimensional D A₂ := hfin₂
  have ha : cubicSum t ∈ A₂ := A₂.algebraMap_mem a
  have ht₀ : t 0 ∈ A₂ := le_adjoinStep A₁ (t 1) (mem_adjoinStep A (t 0))
  have ht₁ : t 1 ∈ A₂ := mem_adjoinStep A₁ (t 1)
  have ht₂ : t 2 ∈ A₂ := by
    have he : t 2 = cubicSum t - t 0 - t 1 := by unfold cubicSum; ring
    rw [he]
    exact A₂.sub_mem (A₂.sub_mem ha ht₀) ht₁
  have ht (j : Fin 3) : t j ∈ A₂ := by fin_cases j <;> assumption
  have hs : s ∈ D := subset_adjoin F _ (by simp [gaussianCoordinates])
  have hrequired : ∀ x ∈ List.ofFn r, x ^ 4 ∈ A₂ := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change r 3 ^ 4 ∈ A₂
      rw [helliptic]
      have hs' : s ∈ A₂ := A₂.algebraMap_mem ⟨s, hs⟩
      exact A₂.mul_mem (pow_mem hs' 3) (pow_mem (A₂.sub_mem hs' A₂.one_mem) 3)
    · rw [hcurve j]
      exact A₂.prod_mem fun i _ => A₂.sub_mem (ht j)
        (A₂.algebraMap_mem ⟨_, D.algebraMap_mem (p i)⟩)
  obtain ⟨hfinE, hleE⟩ := degree_bound_adjoinList A₂ (List.ofFn r) hrequired
  have hrE (j : Fin 4) : r j ∈ E := mem_adjoinList A₂ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hξ : rootProduct r ∈ E := E.prod_mem fun j _ => hrE j
  have hξne : rootProduct r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hr j
  have hxD : descendedX r x₀ ∈ D := subset_adjoin F _ (by simp [gaussianCoordinates])
  have hyD : descendedY r y₀ ∈ D := subset_adjoin F _ (by simp [gaussianCoordinates])
  have hx : descendedX r x₀ ∈ E := E.algebraMap_mem ⟨descendedX r x₀, hxD⟩
  have hy : descendedY r y₀ ∈ E := E.algebraMap_mem ⟨descendedY r y₀, hyD⟩
  have hx₀ : x₀ ∈ E := by
    have h := E.div_mem hx (pow_mem hξ 2)
    rw [descendedX, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hξne)] at h
    exact h
  have hy₀ : y₀ ∈ E := by
    have h := E.div_mem hy (pow_mem hξ 3)
    rw [descendedY, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hξne)] at h
    exact h
  have htop : E = ⊤ := top_of_generation D E hgen (by
    rintro z ((⟨j, rfl⟩ | ⟨j, rfl⟩) | hz)
    · exact le_adjoinList A₂ _ (ht j)
    · exact hrE j
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact E.algebraMap_mem ⟨_, hs⟩
      · exact hx₀
      · exact hy₀)
  have htower : Module.finrank D E ≤ 3 * 2 * 4 ^ 4 := by
    have ha' : Module.finrank D A = 1 := IntermediateField.finrank_bot
    have h₁ : Module.finrank D A₁ ≤ 3 := by simpa [A₁, ha'] using hle₁
    have h₂ : Module.finrank D A₂ ≤ 3 * 2 := hle₂.trans (Nat.mul_le_mul_right 2 h₁)
    simpa only [E, List.length_ofFn] using hleE.trans (Nat.mul_le_mul_right (4 ^ 4) h₂)
  let e : E ≃ₐ[D] L := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  exact ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective,
    e.toLinearEquiv.finrank_eq ▸ htower⟩

/-- Evaluation of the monic cubic at a branch point, expressed in the three
elementary symmetric coordinates. -/
def incidenceValue (t : Fin 3 → L) (a : L) : L :=
  a ^ 3 - cubicSum t * a ^ 2 + cubicPairSum t * a - cubicProduct t

theorem incidenceValue_eq_prod (t : Fin 3 → L) (a : L) :
    incidenceValue t a = ∏ j, (a - t j) := by
  simp only [Fin.prod_univ_three, incidenceValue, cubicSum, cubicPairSum, cubicProduct]
  ring

theorem rootProduct_fourth (p : Fin 8 → F) (t : Fin 3 → L) (s : L) (r : Fin 4 → L)
    (hcurve : ∀ j : Fin 3, r j.castSucc ^ 4 = ∏ a, (t j - algebraMap F L (p a)))
    (helliptic : r 3 ^ 4 = s ^ 3 * (s - 1) ^ 3) :
    rootProduct r ^ 4 = (∏ a, incidenceValue t (algebraMap F L (p a))) * s ^ 3 * (s - 1) ^ 3 := by
  have hfirst : (∏ j : Fin 3, r j.castSucc ^ 4) = ∏ a, incidenceValue t (algebraMap F L (p a)) := by
    simp only [hcurve]
    rw [Finset.prod_comm]
    calc
      _ = ∏ a, -incidenceValue t (algebraMap F L (p a)) := by
        apply Finset.prod_congr rfl
        intro a _
        rw [incidenceValue_eq_prod, Fin.prod_univ_three, Fin.prod_univ_three]
        ring
      _ = (∏ _ : Fin 8, (-1 : L)) * ∏ a, incidenceValue t (algebraMap F L (p a)) := by
        rw [← Finset.prod_mul_distrib]
        simp
      _ = _ := by norm_num
  rw [rootProduct, ← Finset.prod_pow, Fin.prod_univ_castSucc]
  change (∏ j : Fin 3, r j.castSucc ^ 4) * r 3 ^ 4 = _
  rw [helliptic, hfirst]
  ring

/-- The equation of the two generators of the invariant field over the symmetric base.
The product over the eight incidence forms is `P₄ Q₄` in the manuscript. -/
theorem descendedWeierstrass (p : Fin 8 → F) (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L)
    (hcurve : ∀ j : Fin 3, r j.castSucc ^ 4 = ∏ a, (t j - algebraMap F L (p a)))
    (helliptic : r 3 ^ 4 = s ^ 3 * (s - 1) ^ 3) (he₀ : y₀ ^ 2 = x₀ ^ 3 + x₀) :
    descendedY r y₀ ^ 2 = descendedX r x₀ ^ 3 +
      (∏ a, incidenceValue t (algebraMap F L (p a))) * s ^ 3 * (s - 1) ^ 3 * descendedX r x₀ := by
  rw [descendedY, descendedX, mul_pow, he₀, ← rootProduct_fourth p t s r hcurve helliptic]
  ring

end Degree

section FixedField

variable {F L G : Type*} [Field F] [Field L] [Algebra F L] [Group G] [Fintype G]
    [MulSemiringAction G L] [SMulCommClass G F L] [FaithfulSMul G L]

omit [Group G] in
private theorem gaussianGroup_card (e : G ≃ (Fin 4 → ZMod 4) × Equiv.Perm (Fin 3)) :
    Fintype.card G = 3 * 2 * 4 ^ 4 := by
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  decide

private theorem eq_fixedField_of_degree_bound (D : IntermediateField F L)
    (hsub : D ≤ FixedPoints.intermediateField (F := F) G)
    [FiniteDimensional D L] (hdeg : Module.finrank D L ≤ 3 * 2 * 4 ^ 4)
    (e : G ≃ (Fin 4 → ZMod 4) × Equiv.Perm (Fin 3)) :
    D = FixedPoints.intermediateField (F := F) G := by
  let M := IntermediateField.extendScalars hsub
  have hcard : Module.finrank M L = 3 * 2 * 4 ^ 4 :=
    (FixedPoints.finrank_eq_card G L).trans (gaussianGroup_card e)
  have hmul := Module.finrank_mul_finrank D M L
  have hp : 0 < Module.finrank D M := Module.finrank_pos
  have hm : Module.finrank D M = 1 := by
    rw [hcard] at hmul
    norm_num at hdeg hmul
    omega
  have hbot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp hm
  simpa only [M, IntermediateField.extendScalars_restrictScalars,
    IntermediateField.restrictScalars_bot_eq_self] using
    (congrArg (IntermediateField.restrictScalars F) hbot).symm

/-- The proposed Gaussian field is the actual fixed intermediate field. The
cardinality comes from the four deck exponents and the permutation of three
ordered factors. -/
theorem descendedField_eq_fixedField
    (e : G ≃ (Fin 4 → ZMod 4) × Equiv.Perm (Fin 3))
    (p : Fin 8 → F) (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L)
    (hcurve : ∀ j : Fin 3, r j.castSucc ^ 4 = ∏ a, (t j - algebraMap F L (p a)))
    (helliptic : r 3 ^ 4 = s ^ 3 * (s - 1) ^ 3) (hr : ∀ j, r j ≠ 0)
    (hgen : IntermediateField.adjoin F (productCoordinates t s r x₀ y₀) = ⊤)
    (hfix : ∀ g : G, ∀ z ∈ gaussianCoordinates t s r x₀ y₀, g • z = z) :
    descendedField (F := F) t s r x₀ y₀ = FixedPoints.intermediateField (F := F) G := by
  obtain ⟨hfin, hdeg⟩ := degree_bound p t s r x₀ y₀ hcurve helliptic hr hgen
  let _ : FiniteDimensional (descendedField (F := F) t s r x₀ y₀) L := hfin
  refine eq_fixedField_of_degree_bound _ (adjoin_le_iff.mpr ?_) hdeg e
  intro z hz
  apply FixedPoints.mem_intermediateField_iff.mpr
  intro g
  exact hfix g z hz

end FixedField

section CoordinateAction

variable {F L G : Type*} [Field F] [Field L] [Algebra F L] [CharZero L]
    [Group G] [Fintype G] [MulSemiringAction G L] [SMulCommClass G F L]

/-- The permutation of the first three covering roots, fixing the auxiliary root. -/
def rootPermutation (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
  (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).symm.trans
    ((σ.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv)

/-- Action on the displayed coordinates of the three covering curves and the two
elliptic curves. The indexing of the group elements follows the semidirect product. -/
def CoordinateAction (e : G ≃ (Fin 4 → ZMod 4) × Equiv.Perm (Fin 3))
    (i : L) (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L) : Prop :=
  ∀ g : G,
    let j : Fin 4 → ℕ := fun a => ((e g).1 a).val
    let σ := (e g).2
    g • s = s ∧
      (∀ a, g • t a = t (σ a)) ∧
      (∀ a, g • r a = i ^ j a * r (rootPermutation σ a)) ∧
      g • x₀ = (-1 : L) ^ (∑ a, j a) * x₀ ∧
      g • y₀ = i ^ (∑ a, j a) * y₀

private theorem cubicSymmetric_perm (t : Fin 3 → L) (σ : Equiv.Perm (Fin 3)) :
    cubicSum (t ∘ σ) = cubicSum t ∧ cubicPairSum (t ∘ σ) = cubicPairSum t ∧
      cubicProduct (t ∘ σ) = cubicProduct t := by
  have hs := Equiv.sum_comp σ t
  have hs₂ := Equiv.sum_comp σ (fun a => (t a) ^ 2)
  have hp := Equiv.prod_comp σ t
  simp only [Fin.sum_univ_three] at hs hs₂
  simp only [Fin.prod_univ_three] at hp
  refine ⟨hs, ?_, hp⟩
  have hq := congrArg (fun x : L => x ^ 2) hs
  have hn : (2 : L) * (cubicPairSum (t ∘ σ) - cubicPairSum t) = 0 := by
    simp only [cubicPairSum, Function.comp_apply]
    linear_combination hq - hs₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (by norm_num))

omit [Fintype G] in
private theorem gaussianCoordinates_fixed
    (e : G ≃ (Fin 4 → ZMod 4) × Equiv.Perm (Fin 3)) (i : L) (hi : i ^ 2 = -1)
    (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L)
    (hact : CoordinateAction e i t s r x₀ y₀) :
    ∀ g : G, ∀ z ∈ gaussianCoordinates t s r x₀ y₀, g • z = z := by
  intro g z hz
  let σ := (e g).2
  let j : Fin 4 → ℕ := fun a => ((e g).1 a).val
  let τ := rootPermutation σ
  let ρ := MulSemiringAction.toRingHom G L g
  obtain ⟨hs, ht, hr, hx, hy⟩ := hact g
  have ht' (a : Fin 3) : ρ (t a) = t (σ a) := ht a
  have hξ : ρ (rootProduct r) = ∏ a, i ^ j a * r (τ a) := by
    rw [rootProduct, map_prod]
    exact Finset.prod_congr rfl fun a _ => hr a
  have hx' : ρ x₀ = (-1 : L) ^ (∑ a, j a) * x₀ := hx
  have hy' : ρ y₀ = i ^ (∑ a, j a) * y₀ := hy
  obtain ⟨hsym₁, hsym₂, hsym₃⟩ := cubicSymmetric_perm t σ
  obtain ⟨hrotX, hrotY⟩ := GaussianQuotient.matching_rotation_fixes_coordinates
    i hi (fun a => r (τ a)) j x₀ y₀
  have hperm := GaussianQuotient.rootProduct_perm r τ
  simp only [gaussianCoordinates, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · change ρ (cubicSum t) = _
    simpa only [cubicSum, map_add, ht', Function.comp_apply] using hsym₁
  · change ρ (cubicPairSum t) = _
    simpa only [cubicPairSum, map_add, map_mul, ht', Function.comp_apply] using hsym₂
  · change ρ (cubicProduct t) = _
    simpa only [cubicProduct, map_mul, ht', Function.comp_apply] using hsym₃
  · exact hs
  · change ρ (descendedX r x₀) = _
    rw [descendedX, map_mul, map_pow, hξ, hx']
    simpa only [rootProduct, hperm] using hrotX
  · change ρ (descendedY r y₀) = _
    rw [descendedY, map_mul, map_pow, hξ, hy']
    simpa only [rootProduct, hperm] using hrotY

private theorem primitive_fourth_root (i : L) (hi : i ^ 2 = -1) : IsPrimitiveRoot i 4 := by
  apply IsPrimitiveRoot.mk_of_lt i (by decide)
  · rw [show i ^ 4 = (i ^ 2) ^ 2 by ring, hi]
    norm_num
  · intro n hn hn₄ h
    interval_cases n
    · have he : i = 1 := by simpa using h
      norm_num [he] at hi
    · rw [hi] at h
      norm_num at h
    · have he : i = -1 := by
        rw [show i ^ 3 = i ^ 2 * i by ring, hi] at h
        linear_combination -h
      norm_num [he] at hi

omit [Fintype G] in
private theorem faithful_from_coordinates
    (e : G ≃ (Fin 4 → ZMod 4) × Equiv.Perm (Fin 3)) (i : L) (hi : i ^ 2 = -1)
    (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L)
    (hact : CoordinateAction e i t s r x₀ y₀) (ht : Function.Injective t) (hr : ∀ a, r a ≠ 0) :
    FaithfulSMul G L := by
  refine ⟨fun {g g'} hg => ?_⟩
  obtain ⟨_, hgt, hgr, _, _⟩ := hact g
  obtain ⟨_, hg't, hg'r, _, _⟩ := hact g'
  have hσ : (e g).2 = (e g').2 := by
    apply Equiv.ext
    intro a
    exact ht ((hgt a).symm.trans ((hg (t a)).trans (hg't a)))
  apply e.injective
  apply Prod.ext _ hσ
  funext a
  apply ZMod.val_injective 4
  apply (primitive_fourth_root i hi).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have h := hg (r a)
  rw [hgr a, hg'r a, hσ] at h
  exact mul_right_cancel₀ (hr (rootPermutation (e g').2 a)) h

/-- The fixed-field statement from the Gaussian coordinate action. Faithfulness follows
from the distinct ordered parameters and the nonzero covering coordinates. -/
theorem descendedField_eq_fixedField_of_coordinate_action
    (e : G ≃ (Fin 4 → ZMod 4) × Equiv.Perm (Fin 3)) (i : L) (hi : i ^ 2 = -1)
    (p : Fin 8 → F) (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L)
    (hcurve : ∀ j : Fin 3, r j.castSucc ^ 4 = ∏ a, (t j - algebraMap F L (p a)))
    (helliptic : r 3 ^ 4 = s ^ 3 * (s - 1) ^ 3) (hr : ∀ a, r a ≠ 0)
    (ht : Function.Injective t)
    (hgen : IntermediateField.adjoin F (productCoordinates t s r x₀ y₀) = ⊤)
    (hact : CoordinateAction e i t s r x₀ y₀) :
    descendedField (F := F) t s r x₀ y₀ = FixedPoints.intermediateField (F := F) G := by
  let _ : FaithfulSMul G L := faithful_from_coordinates e i hi t s r x₀ y₀ hact ht hr
  exact descendedField_eq_fixedField e p t s r x₀ y₀ hcurve helliptic hr hgen
    (gaussianCoordinates_fixed e i hi t s r x₀ y₀ hact)

theorem descendedField_galois_degree
    (e : G ≃ (Fin 4 → ZMod 4) × Equiv.Perm (Fin 3)) (i : L) (hi : i ^ 2 = -1)
    (p : Fin 8 → F) (t : Fin 3 → L) (s : L) (r : Fin 4 → L) (x₀ y₀ : L)
    (hcurve : ∀ j : Fin 3, r j.castSucc ^ 4 = ∏ a, (t j - algebraMap F L (p a)))
    (helliptic : r 3 ^ 4 = s ^ 3 * (s - 1) ^ 3) (hr : ∀ a, r a ≠ 0)
    (ht : Function.Injective t)
    (hgen : IntermediateField.adjoin F (productCoordinates t s r x₀ y₀) = ⊤)
    (hact : CoordinateAction e i t s r x₀ y₀) :
    IsGalois (descendedField (F := F) t s r x₀ y₀) L ∧
      Module.finrank (descendedField (F := F) t s r x₀ y₀) L = 1536 := by
  let _ : FaithfulSMul G L := faithful_from_coordinates e i hi t s r x₀ y₀ hact ht hr
  rw [descendedField_eq_fixedField_of_coordinate_action e i hi p t s r x₀ y₀
    hcurve helliptic hr ht hgen hact]
  exact ⟨inferInstanceAs (IsGalois (FixedPoints.subfield G L) L),
    (FixedPoints.finrank_eq_card G L).trans (gaussianGroup_card e)⟩

end CoordinateAction

end

end Mumford.GaussianInvariantField
