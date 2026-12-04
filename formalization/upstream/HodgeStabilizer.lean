import MumfordUpstream.HodgeCircle
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The rational algebraic stabilizer of an abelian Hodge class

In rational degree-one coordinates, the entries of the exterior action
are minors. Thus the equations fixing a rational exterior vector have
rational coefficients. Each equation vanishes on the complexified Hodge
circle and consequently on its rational Zariski closure.
-/

namespace Mumford.HodgeCircle

noncomputable section

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM ExteriorBaseChange.CM
open Mumford.ExteriorSquare
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def endomorphismMatrix {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) (T : Module.End ℂ V) : Matrix ι ι ℂ :=
  fun i j => b.repr (T (b j)) i

private def evaluate (M : Matrix ι ι ℂ) : MvPolynomial (ι × ι) ℚ →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij => M ij.1 ij.2)

/-- The rational Zariski closure in matrix space, used only for the
polynomial equations of the linear stabilizer. -/
def rationalClosure (S : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) :=
  {M | ∀ P, (∀ N ∈ S, evaluate N P = 0) → evaluate M P = 0}

variable {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

def circleMatrices (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U) : Set (Matrix ι ι ℂ) :=
  Set.range (fun z => endomorphismMatrix (b.baseChange ℂ) (weightOneAction H z))

/-- A subgroup of the degree-one complex linear group cut out by rational equations. -/
def IsRationalAlgebraic (b : Basis ι ℚ U)
    (G : Subgroup (Complexification U ≃ₗ[ℂ] Complexification U)) : Prop :=
  ∃ P : Set (MvPolynomial (ι × ι) ℚ), ∀ T,
    T ∈ G ↔ ∀ f ∈ P, evaluate (endomorphismMatrix (b.baseChange ℂ) T.toLinearMap) f = 0

private def rationalAlgebraicSubgroupsContaining (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U) :
    Set (Subgroup (Complexification U ≃ₗ[ℂ] Complexification U)) :=
  {G | IsRationalAlgebraic b G ∧ ∀ z : ℂˣ, weightOneEquiv H z ∈ G}

/-- The smallest rational algebraic subgroup of the degree-one linear group
containing the complexified Hodge circle. -/
def rationalAlgebraicHodgeGroup (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U) :
    Subgroup (Complexification U ≃ₗ[ℂ] Complexification U) :=
  sInf (rationalAlgebraicSubgroupsContaining H b)

theorem rationalAlgebraicHodgeGroup_le (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U)
    {G : Subgroup (Complexification U ≃ₗ[ℂ] Complexification U)} (hG : IsRationalAlgebraic b G)
    (hcircle : ∀ z : ℂˣ, weightOneEquiv H z ∈ G) : rationalAlgebraicHodgeGroup H b ≤ G :=
  sInf_le ⟨hG, hcircle⟩

theorem weightOneEquiv_mem_rationalAlgebraicHodgeGroup (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U)
    (z : ℂˣ) : weightOneEquiv H z ∈ rationalAlgebraicHodgeGroup H b :=
  Subgroup.mem_sInf.mpr fun _ hG => hG.2 z

theorem rationalAlgebraicHodgeGroup_isRationalAlgebraic (H : WeightOneHodgeStructure U)
    (b : Basis ι ℚ U) : IsRationalAlgebraic b (rationalAlgebraicHodgeGroup H b) := by
  classical
  let S := rationalAlgebraicSubgroupsContaining H b
  let P (G : S) := Classical.choose G.property.1
  use ⋃ G : S, P G
  intro T
  constructor
  · intro h f hf
    obtain ⟨G, hG⟩ := Set.mem_iUnion.mp hf
    exact (Classical.choose_spec G.property.1 T).mp (Subgroup.mem_sInf.mp h G.val G.property) f hG
  · intro h
    apply Subgroup.mem_sInf.mpr
    intro G hG
    apply (Classical.choose_spec (show IsRationalAlgebraic b G from hG.1) T).mpr
    intro f hf
    exact h f (Set.mem_iUnion.mpr ⟨⟨G, hG⟩, hf⟩)

/-- Rational equations are preserved by coefficient conjugation in a rational basis. -/
theorem IsRationalAlgebraic.mem_of_galois_matrix {b : Basis ι ℚ U}
    {G : Subgroup (Complexification U ≃ₗ[ℂ] Complexification U)} (hG : IsRationalAlgebraic b G)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {T S : Complexification U ≃ₗ[ℂ] Complexification U}
    (hTS : ∀ i j, endomorphismMatrix (b.baseChange ℂ) S.toLinearMap i j =
      σ (endomorphismMatrix (b.baseChange ℂ) T.toLinearMap i j)) (hT : T ∈ G) : S ∈ G := by
  let M := endomorphismMatrix (b.baseChange ℂ) T.toLinearMap
  let N := endomorphismMatrix (b.baseChange ℂ) S.toLinearMap
  have he (f : MvPolynomial (ι × ι) ℚ) : evaluate N f = σ (evaluate M f) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp only [evaluate, MvPolynomial.eval₂Hom_C, AlgEquiv.commutes]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f ij hf =>
      rw [map_mul, map_mul, map_mul, hf]
      simp only [evaluate, MvPolynomial.eval₂Hom_X']
      exact congrArg (fun x => σ (evaluate M f) * x) (hTS ij.1 ij.2)
  obtain ⟨P, hP⟩ := hG
  apply (hP S).mpr
  intro f hf
  exact (he f).trans (by rw [(hP T).mp hT f hf, map_zero])

theorem rationalAlgebraicHodgeGroup_mem_of_galois_matrix (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {T S : Complexification U ≃ₗ[ℂ] Complexification U}
    (hTS : ∀ i j, endomorphismMatrix (b.baseChange ℂ) S.toLinearMap i j =
      σ (endomorphismMatrix (b.baseChange ℂ) T.toLinearMap i j))
    (hT : T ∈ rationalAlgebraicHodgeGroup H b) : S ∈ rationalAlgebraicHodgeGroup H b :=
  (rationalAlgebraicHodgeGroup_isRationalAlgebraic H b).mem_of_galois_matrix σ hTS hT

private def fixedCoordinate (n : ℕ) (x : Set.powersetCard ι n → ℚ)
    (s : Set.powersetCard ι n) : MvPolynomial (ι × ι) ℚ :=
  ∑ t, MvPolynomial.C (x t) *
    (Matrix.of fun j i : Fin n => MvPolynomial.X
      (Set.powersetCard.ofFinEmbEquiv.symm s i, Set.powersetCard.ofFinEmbEquiv.symm t j)).det -
    MvPolynomial.C (x s)

omit [Fintype ι] [FiniteDimensional ℚ U] in
private theorem exteriorMap_coordinate (n : ℕ) (b : Basis ι ℂ (Complexification U))
    (T : Module.End ℂ (Complexification U)) (s t : Set.powersetCard ι n) :
    (b.exteriorPower n).repr (exteriorPower.map n T ((b.exteriorPower n) t)) s =
      (Matrix.of fun j i : Fin n => endomorphismMatrix b T
        (Set.powersetCard.ofFinEmbEquiv.symm s i) (Set.powersetCard.ofFinEmbEquiv.symm t j)).det := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

omit [FiniteDimensional ℚ U] in
private theorem evaluate_fixedCoordinate (n : ℕ) (b : Basis ι ℚ U)
    (T : Module.End ℂ (Complexification U)) (w : ⋀[ℚ]^n U) (s : Set.powersetCard ι n) :
    let e := exteriorBaseChangeEquiv ℂ U n
    let x := e ((1 : ℂ) ⊗ₜ[ℚ] w)
    let B := (b.baseChange ℂ).exteriorPower n
    evaluate (endomorphismMatrix (b.baseChange ℂ) T) (fixedCoordinate n ((b.exteriorPower n).repr w) s) =
      B.repr (exteriorPower.map n T x) s - B.repr x s := by
  intro e x B
  have hx (t : Set.powersetCard ι n) :
      B.repr x t = algebraMap ℚ ℂ ((b.exteriorPower n).repr w t) := by
    change ((b.baseChange ℂ).exteriorPower n).repr (exteriorBaseChangeEquiv ℂ U n ((1 : ℂ) ⊗ₜ[ℚ] w)) t = _
    rw [exteriorBaseChangeEquiv_apply, exteriorBaseChange_repr, Basis.baseChange_repr_tmul,
      Algebra.smul_def, mul_one]
  have hmap : B.repr (exteriorPower.map n T x) s =
      ∑ t, B.repr x t * B.repr (exteriorPower.map n T (B t)) s := by
    have h := congrArg (fun y => B.repr (exteriorPower.map n T y) s) (B.sum_repr x)
    simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] using h.symm
  rw [hmap]
  simp only [fixedCoordinate, map_sub, map_sum, map_mul, evaluate, MvPolynomial.eval₂Hom_C]
  rw [hx]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [hx, exteriorMap_coordinate, RingHom.map_det]
  congr 2
  ext j i
  change evaluate (endomorphismMatrix (b.baseChange ℂ) T) (MvPolynomial.X _) = _
  exact MvPolynomial.eval₂Hom_X' _ _ _

private def exteriorStabilizer (n : ℕ) (w : ⋀[ℂ]^n (Complexification U)) :
    Subgroup (Complexification U ≃ₗ[ℂ] Complexification U) where
  carrier := {T | exteriorPower.map n T.toLinearMap w = w}
  one_mem' := by
    change exteriorPower.map n LinearMap.id w = w
    rw [exteriorPower.map_id, LinearMap.id_apply]
  mul_mem' {S T} hS hT := by
    change exteriorPower.map n S.toLinearMap w = w at hS
    change exteriorPower.map n T.toLinearMap w = w at hT
    change exteriorPower.map n (S.toLinearMap.comp T.toLinearMap) w = w
    rw [exteriorPower.map_comp, LinearMap.comp_apply, hT, hS]
  inv_mem' {T} hT := by
    change exteriorPower.map n T.toLinearMap w = w at hT
    change exteriorPower.map n T.symm.toLinearMap w = w
    have h := congrArg (exteriorPower.map n T.symm.toLinearMap) hT
    change exteriorPower.map n T.symm.toLinearMap (exteriorPower.map n T.toLinearMap w) = _ at h
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp] at h
    have hc : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact T.symm_apply_apply v
    rwa [hc, exteriorPower.map_id, LinearMap.id_apply, eq_comm] at h

omit [FiniteDimensional ℚ U] in
private theorem exteriorStabilizer_isRationalAlgebraic (n : ℕ) (b : Basis ι ℚ U) (w : ⋀[ℚ]^n U) :
    IsRationalAlgebraic b (exteriorStabilizer n (exteriorBaseChangeEquiv ℂ U n ((1 : ℂ) ⊗ₜ[ℚ] w))) := by
  use Set.range (fixedCoordinate n ((b.exteriorPower n).repr w))
  intro T
  change exteriorPower.map n T.toLinearMap _ = _ ↔ _
  constructor
  · intro ht f hf
    obtain ⟨s, rfl⟩ := hf
    rw [evaluate_fixedCoordinate, ht, sub_self]
  · intro h
    apply ((b.baseChange ℂ).exteriorPower n).ext_elem
    intro s
    have he := h _ (Set.mem_range_self s)
    rw [evaluate_fixedCoordinate] at he
    exact sub_eq_zero.mp he

private theorem rationalHodgeClass_exteriorCircle_fixed {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (p : ℕ) (a : A.variety.rationalCohomology (p + p))
    (ha : A.variety.IsRationalHodgeClass p a) (z : ℂˣ) :
    let U := A.variety.rationalCohomology 1
    let e := exteriorBaseChangeEquiv ℂ U (p + p)
    let w := e ((1 : ℂ) ⊗ₜ[ℚ] (C.rational (p + p)).symm a)
    exteriorPower.map (p + p) (weightOneAction H z) w = w := by
  intro V e w
  have h := exteriorAction_on_type H z p p _ (C.rational_hodge_preimage p a ha)
  simp only [Int.sub_self, zpow_zero, Units.val_one, one_smul] at h
  have he := congrArg e h
  change e (e.symm (exteriorPower.map (p + p) (weightOneAction H z) w)) = w at he
  rwa [e.apply_symm_apply] at he

/-- A rational Hodge class is fixed by every degree-one operator whose
matrix lies in the rational Zariski closure of the Hodge circle. -/
theorem rationalHodgeClass_fixed_in_closure {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    [FiniteDimensional ℚ (A.variety.rationalCohomology 1)]
    (T : Module.End ℂ (Complexification (A.variety.rationalCohomology 1)))
    (hT : endomorphismMatrix (b.baseChange ℂ) T ∈ rationalClosure (circleMatrices H b))
    (p : ℕ) (a : A.variety.rationalCohomology (p + p)) (ha : A.variety.IsRationalHodgeClass p a) :
    let U := A.variety.rationalCohomology 1
    let e := exteriorBaseChangeEquiv ℂ U (p + p)
    let w := e ((1 : ℂ) ⊗ₜ[ℚ] (C.rational (p + p)).symm a)
    exteriorPower.map (p + p) T w = w := by
  intro V e w
  let n := p + p
  let x := (C.rational n).symm a
  have hfix (z : ℂˣ) : exteriorPower.map n (weightOneAction H z) w = w :=
    rationalHodgeClass_exteriorCircle_fixed C p a ha z
  apply ((b.baseChange ℂ).exteriorPower n).ext_elem
  intro s
  apply sub_eq_zero.mp
  rw [← evaluate_fixedCoordinate n b T x s]
  apply hT (fixedCoordinate n ((b.exteriorPower n).repr x) s)
  rintro _ ⟨z, rfl⟩
  rw [evaluate_fixedCoordinate, hfix z, sub_self]

#print axioms rationalHodgeClass_fixed_in_closure

/-- An actual rational Hodge class is fixed by the rational algebraic Hodge group. -/
theorem rationalHodgeClass_fixed_in_algebraic_group {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    [FiniteDimensional ℚ (A.variety.rationalCohomology 1)]
    (T : Complexification (A.variety.rationalCohomology 1) ≃ₗ[ℂ]
      Complexification (A.variety.rationalCohomology 1)) (hT : T ∈ rationalAlgebraicHodgeGroup H b)
    (p : ℕ) (a : A.variety.rationalCohomology (p + p)) (ha : A.variety.IsRationalHodgeClass p a) :
    let U := A.variety.rationalCohomology 1
    let e := exteriorBaseChangeEquiv ℂ U (p + p)
    let w := e ((1 : ℂ) ⊗ₜ[ℚ] (C.rational (p + p)).symm a)
    exteriorPower.map (p + p) T.toLinearMap w = w := by
  intro V e w
  exact rationalAlgebraicHodgeGroup_le H b
    (exteriorStabilizer_isRationalAlgebraic (p + p) b ((C.rational (p + p)).symm a))
    (rationalHodgeClass_exteriorCircle_fixed C p a ha) hT

#print axioms rationalAlgebraicHodgeGroup_isRationalAlgebraic
#print axioms rationalAlgebraicHodgeGroup_mem_of_galois_matrix
#print axioms rationalHodgeClass_fixed_in_algebraic_group

end

end Mumford.HodgeCircle
