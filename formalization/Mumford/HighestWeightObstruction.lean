import Mumford.QuaternionicDimension
import Mumford.SplitStandardCommutant

/-! # The minimal dimension of a Mumford highest-weight orbit (§5.2)

An irreducible constituent over a splitting field has three highest weights.
The dimension of its Galois orbit, with multiplicities, is the sum of the
constituent dimensions. The parity assumption below is the specific input
from the real quaternionic standard representation at a compact label.
-/

namespace Mumford.HighestWeightObstruction

abbrev Weight := Fin 3 → ℕ

def support (a : Weight) : Finset (Fin 3) := Finset.univ.filter (fun i => a i ≠ 0)

def weightDimension (a : Weight) : ℕ := ∏ i, (a i + 1)

def singleOne (i : Fin 3) : Weight := fun j => if j = i then 1 else 0

def RealQuaternionicMultiplicityEven (m : Weight → ℕ) (compact : Fin 3) : Prop :=
  Even (m (singleOne compact))

noncomputable def weightOrbit (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight) :
    Finset Weight := by
  classical
  exact Finset.univ.image (fun g : G => a ∘ (g : Equiv.Perm (Fin 3)))

noncomputable def orbitDimension (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight)
    (m : Weight → ℕ) : ℕ := ∑ w ∈ weightOrbit G a, m w * weightDimension w

theorem mem_weightOrbit {G : Subgroup (Equiv.Perm (Fin 3))} {a w : Weight} :
    w ∈ weightOrbit G a ↔ ∃ g : Equiv.Perm (Fin 3), g ∈ G ∧ a ∘ g = w := by
  classical
  unfold weightOrbit
  constructor
  · intro h
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp h
    exact ⟨g, g.property, hg⟩
  · rintro ⟨g, hg, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩

private theorem weightDimension_comp (a : Weight) (g : Equiv.Perm (Fin 3)) :
    weightDimension (a ∘ g) = weightDimension a :=
  Equiv.prod_comp g (fun i => a i + 1)

theorem orbitDimension_eq (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight)
    (m : Weight → ℕ) (hm : ∀ g ∈ G, m (a ∘ g) = m a) :
    orbitDimension G a m = (weightOrbit G a).card * (m a * weightDimension a) := by
  classical
  unfold orbitDimension
  calc
    _ = ∑ _w ∈ weightOrbit G a, (m a * weightDimension a) := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨g, hg, rfl⟩ := mem_weightOrbit.mp hw
      rw [hm g hg, weightDimension_comp]
    _ = _ := by simp

private theorem card_weightOrbit_pos (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight) :
    1 ≤ (weightOrbit G a).card := by
  apply Finset.card_pos.mpr
  exact ⟨a, mem_weightOrbit.mpr ⟨1, G.one_mem, rfl⟩⟩

/-- A uniquely marked label has at least three possible positions in its orbit. -/
theorem card_weightOrbit_ge_three
    (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight)
    (htrans : ∀ i j : Fin 3, ∃ g ∈ G, g i = j)
    (i : Fin 3) (q : ℕ) (hi : a i = q) (hunique : ∀ j, a j = q → j = i) :
    3 ≤ (weightOrbit G a).card := by
  classical
  choose g hg hgi using fun j => htrans j i
  let f (j : Fin 3) : ↥(weightOrbit G a) :=
    ⟨a ∘ g j, mem_weightOrbit.mpr ⟨g j, hg j, rfl⟩⟩
  have hf : Function.Injective f := by
    intro j k hjk
    have h : a (g j j) = a (g k j) := congrFun (congrArg Subtype.val hjk) j
    have h' : a (g k j) = q := by rw [← h, hgi j, hi]
    exact (g k).injective ((hunique _ h').trans (hgi k).symm)
  simpa using Fintype.card_le_of_injective f hf

private theorem pow_support_card_le (a : Weight) : 2 ^ (support a).card ≤ weightDimension a := by
  classical
  calc
    _ = ∏ i ∈ support a, (2 : ℕ) := by simp
    _ = ∏ i : Fin 3, if a i ≠ 0 then (2 : ℕ) else 1 := by
      unfold support
      rw [Finset.prod_filter]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro i _
      split_ifs <;> omega

private theorem factor_le_weightDimension (a : Weight) (i : Fin 3) :
    a i + 1 ≤ weightDimension a := by
  unfold weightDimension
  simpa using
    (Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun j : Fin 3 => a j + 1)
      (Finset.subset_univ ({i} : Finset (Fin 3)))
      (fun _ _ => Nat.zero_le _)
      (fun _ _ _ => Nat.succ_le_succ (Nat.zero_le _)))

private theorem support_card_pos (a : Weight) (ha : a ≠ 0) : 1 ≤ (support a).card := by
  classical
  apply Finset.card_pos.mpr
  by_contra! h
  apply ha
  funext i
  have hi : i ∉ support a := by rw [h]; simp
  simpa [support] using hi

private theorem support_card_le (a : Weight) : (support a).card ≤ 3 := by
  simpa using Finset.card_le_card (Finset.subset_univ (support a))

private theorem eq_ones_of_full_support {a : Weight} (hs : (support a).card = 3)
    (h : weightDimension a ≤ 8) : a = fun _ => 1 := by
  classical
  have hfull : support a = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hs]
  have hpos (i : Fin 3) : 1 ≤ a i := by
    have hi : i ∈ support a := hfull.symm ▸ Finset.mem_univ i
    simp [support] at hi
    omega
  funext i
  by_contra! hi
  have hlt : (∏ _j : Fin 3, (2 : ℕ)) < weightDimension a := by
    apply Finset.prod_lt_prod₀
    · intros; decide
    · intro j _
      exact Nat.succ_le_succ (hpos j)
    · exact ⟨i, Finset.mem_univ _, by have := hpos i; omega⟩
  simp at hlt
  omega

private theorem single_support_bounds
    (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight) (m : Weight → ℕ)
    (htrans : ∀ i j : Fin 3, ∃ g ∈ G, g i = j)
    (hm : ∀ g ∈ G, m (a ∘ g) = m a) (hmpos : 1 ≤ m a)
    (compact : Fin 3) (hcompact : RealQuaternionicMultiplicityEven m compact)
    (hs : (support a).card = 1) : 9 ≤ orbitDimension G a m := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
  have hAi : a i ≠ 0 := by
    have : i ∈ support a := by simp [hi]
    simpa [support] using this
  have hAz {j : Fin 3} (hj : j ≠ i) : a j = 0 := by
    have : j ∉ support a := by simp [hi, hj]
    simpa [support] using this
  have horbit : 3 ≤ (weightOrbit G a).card := by
    apply card_weightOrbit_ge_three G a htrans i (a i) rfl
    intro j hj
    by_contra hne
    exact hAi (hj.symm.trans (hAz hne))
  rw [orbitDimension_eq G a m hm]
  by_cases hai : a i = 1
  · obtain ⟨g, hg, hgi⟩ := htrans compact i
    have hperm : a ∘ g = singleOne compact := by
      funext j
      by_cases hj : j = compact
      · subst j
        simp [singleOne, hgi, hai]
      · have hne : g j ≠ i := fun h => hj (g.injective (h.trans hgi.symm))
        simp [singleOne, hj, hAz hne]
    have hEven : Even (m a) := by
      rw [← hm g hg, hperm]
      exact hcompact
    obtain ⟨k, hk⟩ := hEven
    have hm₂ : 2 ≤ m a := by omega
    have hd : 2 ≤ weightDimension a := by simpa [hs] using pow_support_card_le a
    exact (by decide : 9 ≤ 3 * (2 * 2)).trans (Nat.mul_le_mul horbit (Nat.mul_le_mul hm₂ hd))
  · have hd : 3 ≤ weightDimension a := by
      exact (by omega : 3 ≤ a i + 1).trans (factor_le_weightDimension a i)
    exact Nat.mul_le_mul horbit (Nat.mul_le_mul hmpos hd)

private theorem two_support_bound
    (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight) (m : Weight → ℕ)
    (htrans : ∀ i j : Fin 3, ∃ g ∈ G, g i = j)
    (hm : ∀ g ∈ G, m (a ∘ g) = m a) (hmpos : 1 ≤ m a)
    (hs : (support a).card = 2) : 12 ≤ orbitDimension G a m := by
  classical
  have hc : ((support a)ᶜ).card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hs]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have hZero (j : Fin 3) : a j = 0 ↔ j = i := by
    have hj : j ∈ (support a)ᶜ ↔ j = i := by rw [hi, Finset.mem_singleton]
    simpa [support] using hj
  have horbit := card_weightOrbit_ge_three G a htrans i 0 ((hZero i).2 rfl)
    (fun j hj => (hZero j).1 hj)
  have hd : 4 ≤ weightDimension a := by simpa [hs] using pow_support_card_le a
  rw [orbitDimension_eq G a m hm]
  exact Nat.mul_le_mul horbit (Nat.mul_le_mul hmpos hd)

/-- Every nonzero orbit contributes at least eight dimensions. Equality
is possible only for the tensor of three standard representations with
multiplicity one. -/
theorem minimal_nonzero_orbit
    (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight) (m : Weight → ℕ)
    (htrans : ∀ i j : Fin 3, ∃ g ∈ G, g i = j)
    (ha : a ≠ 0) (hm : ∀ g ∈ G, m (a ∘ g) = m a) (hmpos : 1 ≤ m a)
    (compact : Fin 3) (hcompact : RealQuaternionicMultiplicityEven m compact) :
    8 ≤ orbitDimension G a m ∧
      (orbitDimension G a m = 8 ↔ a = (fun _ => 1) ∧ m a = 1) := by
  classical
  have hl := support_card_pos a ha
  have hu := support_card_le a
  have hcases : (support a).card = 1 ∨ (support a).card = 2 ∨ (support a).card = 3 := by
    omega
  have hones : a = (fun _ => 1) → orbitDimension G a m = m a * 8 := by
    intro he
    have ho : weightOrbit G a = {a} := by
      ext w
      rw [mem_weightOrbit, Finset.mem_singleton]
      constructor
      · rintro ⟨g, _, rfl⟩
        rw [he]
        rfl
      · rintro rfl
        exact ⟨1, G.one_mem, rfl⟩
    have hd : weightDimension a = 8 := by simp [he, weightDimension]
    simp [orbitDimension, ho, hd]
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rcases hcases with h₁ | h₂ | h₃
    · exact (by decide : 8 ≤ 9).trans (single_support_bounds G a m htrans hm hmpos compact hcompact h₁)
    · exact (by decide : 8 ≤ 12).trans (two_support_bound G a m htrans hm hmpos h₂)
    · have hd : 8 ≤ weightDimension a := by simpa [h₃] using pow_support_card_le a
      rw [orbitDimension_eq G a m hm]
      exact Nat.mul_le_mul (card_weightOrbit_pos G a) (Nat.mul_le_mul hmpos hd)
  · intro he
    have hs : (support a).card = 3 := by
      rcases hcases with h₁ | h₂ | h₃
      · have := single_support_bounds G a m htrans hm hmpos compact hcompact h₁
        omega
      · have := two_support_bound G a m htrans hm hmpos h₂
        omega
      · exact h₃
    have hd : weightDimension a ≤ orbitDimension G a m := by
      rw [orbitDimension_eq G a m hm]
      simpa using Nat.mul_le_mul (card_weightOrbit_pos G a) (Nat.mul_le_mul hmpos (le_refl _))
    have ha₁ := eq_ones_of_full_support hs (hd.trans_eq he)
    rw [hones ha₁] at he
    exact ⟨ha₁, by omega⟩
  · rintro ⟨ha₁, hm₁⟩
    simp [hones ha₁, hm₁]

/-- A quadratic field action commuting with the rational representation
is impossible when its commutant consists of rational scalars. -/
theorem quadratic_action_incompatible_with_scalar_commutant
    {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V] [Nontrivial V]
    (hK : Module.finrank ℚ K = 2) (S : Set (Module.End ℚ V))
    (hcommutant : Subalgebra.centralizer ℚ S = ⊥) (φ : K →ₐ[ℚ] Module.End ℚ V)
    (hφ : ∀ k, φ k ∈ Subalgebra.centralizer ℚ S) : False := by
  let φ₀ := φ.codRestrict (⊥ : Subalgebra ℚ (Module.End ℚ V)) (fun k => hcommutant ▸ hφ k)
  let ψ := (Algebra.botEquiv ℚ (Module.End ℚ V)).toAlgHom.comp φ₀
  have hd := LinearMap.finrank_le_finrank_of_injective (f := ψ.toLinearMap) ψ.injective
  simp [hK] at hd

/-- Apply the orbit bound inside a rational representation of dimension eight.
The scalar commutant is the representation-theoretic input in the equality case. -/
theorem quadratic_action_excludes_nonzero_orbit
    {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V] [Nontrivial V]
    (hK : Module.finrank ℚ K = 2) (hV : Module.finrank ℚ V = 8)
    (S : Set (Module.End ℚ V)) (φ : K →ₐ[ℚ] Module.End ℚ V)
    (hφ : ∀ k, φ k ∈ Subalgebra.centralizer ℚ S)
    (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight) (m : Weight → ℕ)
    (htrans : ∀ i j : Fin 3, ∃ g ∈ G, g i = j)
    (ha : a ≠ 0) (hm : ∀ g ∈ G, m (a ∘ g) = m a) (hmpos : 1 ≤ m a)
    (compact : Fin 3) (hcompact : RealQuaternionicMultiplicityEven m compact)
    (hdim : orbitDimension G a m ≤ Module.finrank ℚ V)
    (hscalar : a = (fun _ => 1) → m a = 1 → Subalgebra.centralizer ℚ S = ⊥) : False := by
  have ⟨hmin, heq⟩ := minimal_nonzero_orbit G a m htrans ha hm hmpos compact hcompact
  have h8 : orbitDimension G a m = 8 := by omega
  obtain ⟨ha₁, hm₁⟩ := heq.mp h8
  exact quadratic_action_incompatible_with_scalar_commutant hK S (hscalar ha₁ hm₁) φ hφ

#print axioms minimal_nonzero_orbit
#print axioms quadratic_action_incompatible_with_scalar_commutant
#print axioms quadratic_action_excludes_nonzero_orbit

open QuaternionicDimension SplitStandardCommutant in
/-- The eight-dimensional exclusion from the real multiplicity comparison
and the split standard comparison in the equality case. -/
theorem quadratic_action_excludes_orbit_of_compact_and_split_comparisons
    {K E R : Type*} [Field K] [Algebra ℚ K] [Field E] [Algebra ℚ E]
    [AddCommGroup R] [Module ℝ R]
    (hK : Module.finrank ℚ K = 2) (S : Set (Module.End ℚ (Index → ℚ)))
    (φ : K →ₐ[ℚ] Module.End ℚ (Index → ℚ)) (hφ : ∀ k, φ k ∈ Subalgebra.centralizer ℚ S)
    (G : Subgroup (Equiv.Perm (Fin 3))) (a : Weight) (m : Weight → ℕ)
    (htrans : ∀ i j : Fin 3, ∃ g ∈ G, g i = j)
    (ha : a ≠ 0) (hm : ∀ g ∈ G, m (a ∘ g) = m a) (hmpos : 1 ≤ m a)
    (compact : Fin 3) (ρ : Representation ℝ CompactGroup R)
    [FiniteDimensional ℂ (Representation.IntertwiningMap compactStandard (complexification ρ))]
    (hmult : m (singleOne compact) =
      Module.finrank ℂ (Representation.IntertwiningMap compactStandard (complexification ρ)))
    (hdim : orbitDimension G a m ≤ 8)
    (hsplit : a = (fun _ => 1) → m a = 1 →
      ∃ identify : Module.End E (Index → E) ≃ₐ[E] Module.End E (Index → E),
        ∀ T ∈ Subalgebra.centralizer ℚ S, ∀ (i : Fin 3) (A : Matrix.SpecialLinearGroup (Fin 2) E),
          Commute (identify (Matrix.toLinAlgEquiv'
            ((LinearMap.toMatrixAlgEquiv' T).map (algebraMap ℚ E)))) (labelAction i A)) : False := by
  have hdim₀ : Module.finrank ℚ (Index → ℚ) = 8 := by
    simp [Module.finrank_fintype_fun_eq_card, Index]
  have hmEven : RealQuaternionicMultiplicityEven m compact := by
    unfold RealQuaternionicMultiplicityEven
    rw [hmult]
    exact even_finrank_compact_standard_of_real_representation ρ
  apply quadratic_action_excludes_nonzero_orbit hK hdim₀ S φ hφ G a m htrans ha hm hmpos compact hmEven
  · rwa [hdim₀]
  · intro ha h₁
    obtain ⟨identify, hcompare⟩ := hsplit ha h₁
    exact rational_centralizer_eq_bot_of_split_labels S identify hcompare

end Mumford.HighestWeightObstruction
