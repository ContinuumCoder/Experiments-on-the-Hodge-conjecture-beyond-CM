import MumfordUpstream.GaussianBoundaryParameter
import Mumford.CyclicPeriodCompactTransport
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The complex point map of the Gaussian Weierstrass chart of Section 2.1.
The fibre criterion allows repeated points among the three curve projections. -/

namespace MumfordUpstream.GaussianWeierstrassPointQuotient

open Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.GaussianInvariantField Mumford.GaussianQuotient
open MumfordUpstream.GaussianBoundaryParameter
open scoped BigOperators

noncomputable section

variable {p : IncidenceIndex → ℂ}

def orderedParameter (a : OrderedOpen p) (i : Fin 3) : ℂ :=
  (a.1 i).1.1

def ellipticParameter (a : OrderedOpen p) : ℂ :=
  a.2.2.1.1

def coveringRoots (a : OrderedOpen p) : Fin 4 → ℂ :=
  Fin.lastCases a.2.2.1.2 fun i => (a.1 i).1.2

private abbrev ellipticX (a : OrderedOpen p) : ℂ := a.2.1.1.1
private abbrev ellipticY (a : OrderedOpen p) : ℂ := a.2.1.1.2

/-- The monic cubic whose roots are the three ordered base coordinates. -/
def orderedCubic (t : Fin 3 → ℂ) : ℂ[X] :=
  ∏ i, (X - C (t i))

private theorem orderedCubic_comp (t : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) :
    orderedCubic (t ∘ σ) = orderedCubic t :=
  Equiv.prod_comp σ (fun i => X - C (t i))

private theorem orderedCubic_monic (t : Fin 3 → ℂ) : (orderedCubic t).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (t i)

private theorem orderedCubic_natDegree (t : Fin 3 → ℂ) : (orderedCubic t).natDegree = 3 := by
  unfold orderedCubic
  rw [natDegree_prod _ _ fun i _ => (monic_X_sub_C (t i)).ne_zero]
  simp

private theorem exists_ordering_of_monic_cubic (q : ℂ[X]) (hm : q.Monic)
    (hd : q.natDegree = 3) : ∃ t : Fin 3 → ℂ, orderedCubic t = q := by
  have hs : q.Splits := IsAlgClosed.splits q
  let roots := q.roots.toList
  have hl : roots.length = 3 :=
    (Multiset.length_toList _).trans (hs.natDegree_eq_card_roots.symm.trans hd)
  let t (i : Fin 3) := roots.get (Fin.cast hl.symm i)
  refine ⟨t, ?_⟩
  calc
    orderedCubic t = ∏ i : Fin roots.length, (X - C (roots.get i)) :=
      Equiv.prod_comp (finCongr hl.symm) (fun i => X - C (roots.get i))
    _ = (roots.map fun z => X - C z).prod :=
      Fin.prod_univ_fun_getElem roots (fun z => X - C z)
    _ = (q.roots.map fun z => X - C z).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = q := (hs.eq_prod_roots_of_monic hm).symm

private lemma roots_orderedCubic (t : Fin 3 → ℂ) :
    (orderedCubic t).roots = (Finset.univ : Finset (Fin 3)).val.map t := by
  simpa only [orderedCubic, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
    using roots_multiset_prod_X_sub_C ((Finset.univ : Finset (Fin 3)).val.map t)

/-- Recover the ordering up to permutation, with the multiplicity of each
cubic root counted in the fibre of the ordered tuple. -/
theorem exists_perm_of_orderedCubic_eq (t u : Fin 3 → ℂ)
    (h : orderedCubic t = orderedCubic u) : ∃ σ : Equiv.Perm (Fin 3), u = t ∘ σ := by
  classical
  have hroots := congrArg Polynomial.roots h
  rw [roots_orderedCubic, roots_orderedCubic] at hroots
  have hcount (z : ℂ) : Fintype.card {i // u i = z} = Fintype.card {i // t i = z} := by
    have hz := congrArg (Multiset.count z) hroots.symm
    simp only [Multiset.count_map] at hz
    rw [Fintype.card_subtype, Fintype.card_subtype]
    change (Multiset.filter (fun i => u i = z) Finset.univ.val).card =
      (Multiset.filter (fun i => t i = z) Finset.univ.val).card
    simpa only [@eq_comm ℂ] using hz
  let matchRoot (z : ℂ) : {i // u i = z} ≃ {i // t i = z} :=
    Classical.choice (Fintype.card_eq.mp (hcount z))
  refine ⟨Equiv.ofFiberEquiv matchRoot, ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map matchRoot i).symm

private def radicand (p : IncidenceIndex → ℂ) (t : Fin 3 → ℂ) (s : ℂ) : Fin 4 → ℂ :=
  Fin.lastCases (s ^ 3 * (s - 1) ^ 3) (fun i => (coverBranchPolynomial .gaussian p).eval (t i))

private theorem roots_fourth_power (a : OrderedOpen p) (i : Fin 4) :
    coveringRoots a i ^ 4 = radicand p (orderedParameter a) (ellipticParameter a) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [coveringRoots, radicand, Fin.lastCases_last, ellipticParameter]
      using a.2.2.property.2.2
  · simpa only [coveringRoots, radicand, Fin.lastCases_castSucc, orderedParameter,
      CoverType.coverDegree]
      using (a.1 j).property.2

private theorem coveringRoots_ne_zero (a : OrderedOpen p) (i : Fin 4) :
    coveringRoots a i ≠ 0 := by
  intro h
  have hr := roots_fourth_power a i
  rw [h, zero_pow (by decide)] at hr
  revert hr
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [radicand, Fin.lastCases_last, ellipticParameter]
    exact Ne.symm (mul_ne_zero (pow_ne_zero _ a.2.2.property.1)
      (pow_ne_zero _ (sub_ne_zero.mpr a.2.2.property.2.1)))
  · simp only [radicand, Fin.lastCases_castSucc, orderedParameter]
    exact Ne.symm (unbranched_coverEvaluation_ne_zero .gaussian p _ (a.1 j).property.1)

private theorem coeff_eq_radicand_product (p : IncidenceIndex → ℂ) (t : Fin 3 → ℂ) (s : ℂ) :
    (∏ j : IncidenceIndex, (orderedCubic t).eval (p j)) * (s ^ 3 * (s - 1) ^ 3) =
      ∏ i, radicand p t s i := by
  rw [Fin.prod_univ_castSucc]
  simp only [radicand, Fin.lastCases_castSucc, Fin.lastCases_last]
  apply congrArg (fun z : ℂ => z * (s ^ 3 * (s - 1) ^ 3))
  have hp (j : IncidenceIndex) : branchExponent .gaussian j = 1 := by
    cases j <;> rfl
  simp only [orderedCubic, eval_prod, eval_sub, eval_X, eval_C, coverEvaluation_product, hp, pow_one]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∏ j : IncidenceIndex, (-1 : ℂ) * (t i - p j) := by
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      norm_num [Fintype.card_sum]

set_option maxHeartbeats 1500000 in
/-- The Gaussian Weierstrass chart in terms of the monic cubic,
the auxiliary base coordinate and the two descended elliptic coordinates. -/
@[ext]
structure WeierstrassPoint (p : IncidenceIndex → ℂ) where
  cubic : ℂ[X]
  s : ℂ
  x : ℂ
  y : ℂ
  equation : y ^ 2 = x ^ 3 +
    ((∏ j : IncidenceIndex, cubic.eval (p j)) * (s ^ 3 * (s - 1) ^ 3)) * x

/-- The explicit Weierstrass map on the branch-free ordered open. -/
def toWeierstrassPoint (a : OrderedOpen p) : WeierstrassPoint p where
  cubic := orderedCubic (orderedParameter a)
  s := ellipticParameter a
  x := descendedX (coveringRoots a) (ellipticX a)
  y := descendedY (coveringRoots a) (ellipticY a)
  equation := by
    rw [coeff_eq_radicand_product]
    exact descended_weierstrass_equation (coveringRoots a)
      (radicand p (orderedParameter a) (ellipticParameter a))
      (ellipticX a) (ellipticY a) (roots_fourth_power a) a.2.1.property.2

/-- The finite Gaussian Weierstrass chart with the incidence planes,
the two auxiliary branch parameters and the zero section coordinate removed. -/
def IsBranchFree (w : WeierstrassPoint p) : Prop :=
  w.cubic.Monic ∧ w.cubic.natDegree = 3 ∧ (∀ j, w.cubic.eval (p j) ≠ 0) ∧
    w.s ≠ 0 ∧ w.s ≠ 1 ∧ w.x ≠ 0

abbrev BranchFreeWeierstrass (p : IncidenceIndex → ℂ) :=
  {w : WeierstrassPoint p // IsBranchFree w}

theorem toWeierstrassPoint_isBranchFree (a : OrderedOpen p) : IsBranchFree (toWeierstrassPoint a) := by
  have hξ : rootProduct (coveringRoots a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => coveringRoots_ne_zero a i
  refine ⟨orderedCubic_monic _, orderedCubic_natDegree _, fun j => ?_,
    a.2.2.property.1, a.2.2.property.2.1, mul_ne_zero (pow_ne_zero 2 hξ) a.2.1.property.1⟩
  change (orderedCubic (orderedParameter a)).eval (p j) ≠ 0
  simp only [orderedCubic, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    sub_ne_zero.mpr fun h => (a.1 i).property.1 ⟨j, h⟩

def toBranchFreeWeierstrass (a : OrderedOpen p) : BranchFreeWeierstrass p :=
  ⟨toWeierstrassPoint a, toWeierstrassPoint_isBranchFree a⟩

/-- Each complex point of the specified affine Weierstrass chart has a lift
to the three finite covering-curve charts and the two elliptic charts. -/
theorem toBranchFreeWeierstrass_surjective : Function.Surjective (toBranchFreeWeierstrass (p := p)) := by
  intro ⟨w, hm, hd, hbranch, hs₀, hs₁, hx⟩
  obtain ⟨t, ht⟩ := exists_ordering_of_monic_cubic w.cubic hm hd
  have hAvoid (i : Fin 3) : t i ∉ Set.range p := by
    rintro ⟨j, hj⟩
    apply hbranch j
    rw [← ht]
    simp only [orderedCubic, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hj)
  have hrad (i : Fin 4) : radicand p t w.s i ≠ 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [radicand, Fin.lastCases_last] using
        mul_ne_zero (pow_ne_zero 3 hs₀) (pow_ne_zero 3 (sub_ne_zero.mpr hs₁))
    · simpa only [radicand, Fin.lastCases_castSucc] using
        unbranched_coverEvaluation_ne_zero .gaussian p _ (hAvoid j)
  choose r hr using fun i : Fin 4 => IsAlgClosed.exists_pow_nat_eq (radicand p t w.s i) (by decide : 0 < 4)
  let ξ := rootProduct r
  have hξ : ξ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ h
    exact hrad i (by simp [← hr i, h])
  have hξ₄ : ξ ^ 4 = ∏ i, radicand p t w.s i := by
    change (∏ i, r i) ^ 4 = _
    rw [← Finset.prod_pow]
    simp only [hr]
  let x₀ := w.x / ξ ^ 2
  let y₀ := w.y / ξ ^ 3
  have hx₀ : ξ ^ 2 * x₀ = w.x := mul_div_cancel₀ _ (pow_ne_zero 2 hξ)
  have hy₀ : ξ ^ 3 * y₀ = w.y := mul_div_cancel₀ _ (pow_ne_zero 3 hξ)
  have hEll : y₀ ^ 2 = x₀ ^ 3 + x₀ := by
    have hc := coeff_eq_radicand_product p t w.s
    rw [ht, ← hξ₄] at hc
    apply mul_left_cancel₀ (pow_ne_zero 6 hξ)
    rw [show ξ ^ 6 * y₀ ^ 2 = (ξ ^ 3 * y₀) ^ 2 by ring, hy₀, w.equation, hc, mul_add,
      show ξ ^ 6 * x₀ ^ 3 = (ξ ^ 2 * x₀) ^ 3 by ring,
      show ξ ^ 6 * x₀ = ξ ^ 4 * (ξ ^ 2 * x₀) by ring, hx₀]
  let c (i : Fin 3) : unbranchedCover .gaussian p :=
    ⟨(t i, r i.castSucc), hAvoid i, by
      simpa only [CoverType.coverDegree, radicand, Fin.lastCases_castSucc] using hr i.castSucc⟩
  let a : OrderedOpen p := (c, ⟨(x₀, y₀), div_ne_zero hx (pow_ne_zero 2 hξ), hEll⟩,
    ⟨(w.s, r (Fin.last 3)), hs₀, hs₁, by
      simpa only [radicand, Fin.lastCases_last] using hr (Fin.last 3)⟩)
  have hR : coveringRoots a = r := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [a, coveringRoots, Fin.lastCases_last]
    · simp only [a, c, coveringRoots, Fin.lastCases_castSucc]
  refine ⟨a, Subtype.ext (WeierstrassPoint.ext ?_ rfl ?_ ?_)⟩
  · exact ht
  · change rootProduct (coveringRoots a) ^ 2 * x₀ = w.x
    rw [hR]
    exact hx₀
  · change rootProduct (coveringRoots a) ^ 3 * y₀ = w.y
    rw [hR]
    exact hy₀

/-- The original homogeneous parameter, expressed in the Gaussian
Weierstrass coordinates. -/
def weierstrassParameter (w : BranchFreeWeierstrass p) : ParameterLine :=
  let den := (∏ j : Fin 4, w.1.cubic.eval (p (.inl j))) * w.1.s ^ 2 * (w.1.s - 1)
  Projectivization.mk ℂ ![w.1.x, den] fun h =>
    w.property.2.2.2.2.2 (congrFun h 0)

theorem weierstrassParameter_comp (a : OrderedOpen p) :
    weierstrassParameter (toBranchFreeWeierstrass a) = chartParameter a := by
  have he (z : ℂ) : (orderedCubic (orderedParameter a)).eval z =
      incidenceValue (orderedParameter a) z := by
    rw [incidenceValue_eq_prod]
    simp only [orderedCubic, eval_prod, eval_sub, eval_X, eval_C]
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  simp only [one_smul]
  symm
  change ![descendedX (coveringRoots a) (ellipticX a),
      (∏ j : Fin 4, (orderedCubic (orderedParameter a)).eval (p (.inl j))) *
        ellipticParameter a ^ 2 * (ellipticParameter a - 1)] =
    ![descendedX (coveringRoots a) (ellipticX a),
      parameterDenominator (orderedParameter a) (p ∘ Sum.inl) (ellipticParameter a)]
  simp only [parameterDenominator, firstIncidenceBlock, Function.comp_apply, he]

def permuteRoots (r : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 3)) : Fin 4 → ℂ :=
  Fin.lastCases (r (Fin.last 3)) (fun i => r (σ i).castSucc)

private theorem rootProduct_permuteRoots (r : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 3)) :
    rootProduct (permuteRoots r σ) = rootProduct r := by
  unfold rootProduct
  rw [Fin.prod_univ_castSucc (f := permuteRoots r σ), Fin.prod_univ_castSucc (f := r)]
  simp only [permuteRoots, Fin.lastCases_last,
    Fin.lastCases_castSucc]
  rw [Equiv.prod_comp σ (fun i => r i.castSucc)]

private theorem radicand_comp (t : Fin 3 → ℂ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) :
    radicand p (t ∘ σ) s = permuteRoots (radicand p t s) σ := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [radicand, permuteRoots, Fin.lastCases_last]
  · simp only [radicand, permuteRoots, Fin.lastCases_castSucc, Function.comp_apply]

/-- The finite orbit relation of the manuscript. The powers of `I` rotate
the four roots, and their sum specifies the compensating elliptic rotation. -/
def SameOrbit (a b : OrderedOpen p) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (j : Fin 4 → ℕ),
    (∀ i, j i < 4) ∧
    orderedParameter b = orderedParameter a ∘ σ ∧
    ellipticParameter b = ellipticParameter a ∧
    (∀ i, coveringRoots b i = Complex.I ^ j i * permuteRoots (coveringRoots a) σ i) ∧
    ellipticX b = (-1) ^ (∑ i, j i) * ellipticX a ∧
    ellipticY b = Complex.I ^ (∑ i, j i) * ellipticY a

private theorem matching_coordinates (a b : OrderedOpen p) (σ : Equiv.Perm (Fin 3))
    (j : Fin 4 → ℕ)
    (hr : ∀ i, coveringRoots b i = Complex.I ^ j i * permuteRoots (coveringRoots a) σ i) :
    descendedX (coveringRoots b) ((-1) ^ (∑ i, j i) * ellipticX a) =
      descendedX (coveringRoots a) (ellipticX a) ∧
    descendedY (coveringRoots b) (Complex.I ^ (∑ i, j i) * ellipticY a) =
      descendedY (coveringRoots a) (ellipticY a) := by
  have hrot := matching_rotation_fixes_coordinates Complex.I Complex.I_sq
    (permuteRoots (coveringRoots a) σ) j (ellipticX a) (ellipticY a)
  change descendedX (fun i => Complex.I ^ j i * permuteRoots (coveringRoots a) σ i)
      ((-1) ^ (∑ i, j i) * ellipticX a) = descendedX (permuteRoots (coveringRoots a) σ) (ellipticX a) ∧
    descendedY (fun i => Complex.I ^ j i * permuteRoots (coveringRoots a) σ i)
      (Complex.I ^ (∑ i, j i) * ellipticY a) = descendedY (permuteRoots (coveringRoots a) σ) (ellipticY a)
    at hrot
  rw [← funext hr] at hrot
  simpa only [descendedX, descendedY, rootProduct_permuteRoots] using hrot

/-- Two ordered points have the same Gaussian Weierstrass coordinates
if and only if they are related by the stated group action. -/
theorem toWeierstrassPoint_eq_iff (a b : OrderedOpen p) :
    toWeierstrassPoint a = toWeierstrassPoint b ↔ SameOrbit a b := by
  constructor
  · intro h
    obtain ⟨σ, ht⟩ := exists_perm_of_orderedCubic_eq (orderedParameter a) (orderedParameter b)
      (congrArg WeierstrassPoint.cubic h)
    have hs : ellipticParameter b = ellipticParameter a :=
      (congrArg WeierstrassPoint.s h).symm
    have hpow (i : Fin 4) : coveringRoots b i ^ 4 = permuteRoots (coveringRoots a) σ i ^ 4 := by
      rw [roots_fourth_power, ht, hs, radicand_comp]
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp only [permuteRoots, Fin.lastCases_last, ← roots_fourth_power]
      · simp only [permuteRoots, Fin.lastCases_castSucc, ← roots_fourth_power]
    have hne (i : Fin 4) : permuteRoots (coveringRoots a) σ i ≠ 0 := by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [permuteRoots, Fin.lastCases_last] using coveringRoots_ne_zero a (Fin.last 3)
      · simpa only [permuteRoots, Fin.lastCases_castSucc] using coveringRoots_ne_zero a (σ k).castSucc
    have hex (i : Fin 4) : ∃ j < 4, coveringRoots b i =
        Complex.I ^ j * permuteRoots (coveringRoots a) σ i := by
      have hunit : (coveringRoots b i / permuteRoots (coveringRoots a) σ i) ^ 4 = 1 := by
        rw [div_pow, hpow, div_self (pow_ne_zero _ (hne i))]
      obtain ⟨j, hj, he⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hunit
      exact ⟨j, hj, (eq_div_iff (hne i)).mp he |>.symm⟩
    choose j hj hr using hex
    obtain ⟨hx, hy⟩ := matching_coordinates a b σ j hr
    have hp : rootProduct (coveringRoots b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => coveringRoots_ne_zero b i
    refine ⟨σ, j, hj, ht, hs, hr, ?_, ?_⟩
    · have hcoord : descendedX (coveringRoots a) (ellipticX a) =
          descendedX (coveringRoots b) (ellipticX b) := congrArg WeierstrassPoint.x h
      exact mul_left_cancel₀ (pow_ne_zero 2 hp) (hcoord.symm.trans hx.symm)
    · have hcoord : descendedY (coveringRoots a) (ellipticY a) =
          descendedY (coveringRoots b) (ellipticY b) := congrArg WeierstrassPoint.y h
      exact mul_left_cancel₀ (pow_ne_zero 3 hp) (hcoord.symm.trans hy.symm)
  · rintro ⟨σ, j, _, ht, hs, hr, hx, hy⟩
    obtain ⟨hX, hY⟩ := matching_coordinates a b σ j hr
    apply WeierstrassPoint.ext
    · exact (congrArg orderedCubic ht |>.trans (orderedCubic_comp _ _)).symm
    · exact hs.symm
    · exact (congrArg (descendedX (coveringRoots b)) hx |>.trans hX).symm
    · exact (congrArg (descendedY (coveringRoots b)) hy |>.trans hY).symm

private theorem phase_fourth_power (j : ℕ) : (Complex.I ^ j) ^ 4 = 1 := by
  rw [← pow_mul, Nat.mul_comm j, pow_mul, Complex.isPrimitiveRoot_I.pow_eq_one, one_pow]

/-- A rotation of the four covering roots with its compensating elliptic
rotation, following a permutation of the three curve factors. -/
def rotatedPoint (a : OrderedOpen p) (σ : Equiv.Perm (Fin 3)) (j : Fin 4 → Fin 4) :
    OrderedOpen p := by
  let J := ∑ i, (j i).val
  let ε : ℂ := (-1) ^ J
  let r' (i : Fin 4) := Complex.I ^ (j i).val * permuteRoots (coveringRoots a) σ i
  have hε : ε ^ 2 = 1 := by
    dsimp only [ε]
    rw [← pow_mul, Nat.mul_comm J, pow_mul]
    norm_num
  have hI : (Complex.I ^ J) ^ 2 = ε := by
    rw [← pow_mul, Nat.mul_comm J, pow_mul, Complex.I_sq]
  have h₀ : (Complex.I ^ J * ellipticY a) ^ 2 =
      (ε * ellipticX a) ^ 3 + ε * ellipticX a := by
    have he : ellipticY a ^ 2 = ellipticX a ^ 3 + ellipticX a := a.2.1.property.2
    have hε₃ : ε ^ 3 = ε := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hε, one_mul]
    rw [mul_pow, hI, he, mul_pow, hε₃, mul_add]
  let c (i : Fin 3) : unbranchedCover .gaussian p :=
    ⟨(orderedParameter a (σ i), r' i.castSucc), (a.1 (σ i)).property.1, by
      simp only [CoverType.coverDegree, r', mul_pow, phase_fourth_power, one_mul, permuteRoots,
        coveringRoots, Fin.lastCases_castSucc, orderedParameter]
      exact (a.1 (σ i)).property.2⟩
  exact (c, ⟨(ε * ellipticX a, Complex.I ^ J * ellipticY a),
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) a.2.1.property.1, h₀⟩,
    ⟨(ellipticParameter a, r' (Fin.last 3)), a.2.2.property.1, a.2.2.property.2.1, by
      simp only [r', mul_pow, phase_fourth_power, one_mul, permuteRoots,
        coveringRoots, Fin.lastCases_last, ellipticParameter]
      exact a.2.2.property.2.2⟩)

theorem rotatedPoint_roots (a : OrderedOpen p) (σ : Equiv.Perm (Fin 3))
    (j : Fin 4 → Fin 4) (i : Fin 4) :
    coveringRoots (rotatedPoint a σ j) i = Complex.I ^ (j i).val * permuteRoots (coveringRoots a) σ i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [coveringRoots, Fin.lastCases_last]
    rfl
  · rw [coveringRoots, Fin.lastCases_castSucc]
    rfl

theorem rotatedPoint_sameOrbit (a : OrderedOpen p) (σ : Equiv.Perm (Fin 3))
    (j : Fin 4 → Fin 4) : SameOrbit a (rotatedPoint a σ j) :=
  ⟨σ, fun i => (j i).val, fun i => (j i).isLt, rfl, rfl, rotatedPoint_roots a σ j, rfl, rfl⟩

private def rotationToFibre (a : OrderedOpen p) (g : Equiv.Perm (Fin 3) × (Fin 4 → Fin 4)) :
    {q : OrderedOpen p // toWeierstrassPoint q = toWeierstrassPoint a} :=
  ⟨rotatedPoint a g.1 g.2, ((toWeierstrassPoint_eq_iff _ _).mpr (rotatedPoint_sameOrbit a g.1 g.2)).symm⟩

private theorem rotationToFibre_surjective (a : OrderedOpen p) :
    Function.Surjective (rotationToFibre a) := by
  rintro ⟨q, hq⟩
  obtain ⟨σ, j, hj, ht, hs, hr, hx, hy⟩ := (toWeierstrassPoint_eq_iff a q).mp hq.symm
  refine ⟨(σ, fun i => ⟨j i, hj i⟩), Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · funext i
    apply Subtype.ext
    apply Prod.ext
    · exact (congrFun ht i).symm
    · change ((rotatedPoint a σ (fun i => ⟨j i, hj i⟩)).1 i).val.2 = (q.1 i).val.2
      have h := (rotatedPoint_roots a σ (fun i => ⟨j i, hj i⟩) i.castSucc).trans (hr i.castSucc).symm
      simpa only [coveringRoots, Fin.lastCases_castSucc] using h
  · exact Subtype.ext (Prod.ext hx.symm hy.symm)
  · apply Subtype.ext
    change (rotatedPoint a σ (fun i => ⟨j i, hj i⟩)).2.2.val = q.2.2.val
    apply Prod.ext
    · exact hs.symm
    · have h := (rotatedPoint_roots a σ (fun i => ⟨j i, hj i⟩) (Fin.last 3)).trans
        (hr (Fin.last 3)).symm
      simpa only [coveringRoots, Fin.lastCases_last] using h

theorem sameOrbit_iff_exists_rotation (a b : OrderedOpen p) :
    SameOrbit a b ↔ ∃ g : Equiv.Perm (Fin 3) × (Fin 4 → Fin 4), rotatedPoint a g.1 g.2 = b := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := rotationToFibre_surjective a
      ⟨b, ((toWeierstrassPoint_eq_iff a b).mpr h).symm⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  · rintro ⟨g, rfl⟩
    exact rotatedPoint_sameOrbit a g.1 g.2

private theorem rotationToFibre_injective (a : OrderedOpen p)
    (ha : Function.Injective (orderedParameter a)) : Function.Injective (rotationToFibre a) := by
  intro ⟨σ, j⟩ ⟨τ, k⟩ he
  have he' := congrArg Subtype.val he
  have hσ : σ = τ := by
    apply Equiv.ext
    intro i
    exact ha (congrArg (fun b : OrderedOpen p => orderedParameter b i) he')
  subst τ
  congr 1
  funext i
  apply Fin.ext
  apply Complex.isPrimitiveRoot_I.pow_inj (j i).isLt (k i).isLt
  have hr : permuteRoots (coveringRoots a) σ i ≠ 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [permuteRoots, Fin.lastCases_last] using coveringRoots_ne_zero a (Fin.last 3)
    · simpa only [permuteRoots, Fin.lastCases_castSucc] using coveringRoots_ne_zero a (σ k).castSucc
  apply mul_right_cancel₀ hr
  have hh := congrArg (fun q : OrderedOpen p => coveringRoots q i) he'
  change coveringRoots (rotatedPoint a σ j) i = coveringRoots (rotatedPoint a σ k) i at hh
  simpa only [rotatedPoint_roots] using hh

/-- Over a cubic with distinct roots, the fibre on the marked Gaussian
chart has the order of the rotation-permutation group. -/
theorem card_weierstrassFibre_of_distinct (a : OrderedOpen p)
    (ha : Function.Injective (orderedParameter a)) :
    Nat.card {q : OrderedOpen p // toWeierstrassPoint q = toWeierstrassPoint a} = 1536 := by
  classical
  let e := Equiv.ofBijective (rotationToFibre a) ⟨rotationToFibre_injective a ha, rotationToFibre_surjective a⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun]
  decide

#print axioms toWeierstrassPoint_eq_iff
#print axioms toBranchFreeWeierstrass_surjective
#print axioms weierstrassParameter_comp
#print axioms card_weierstrassFibre_of_distinct

end

end MumfordUpstream.GaussianWeierstrassPointQuotient
