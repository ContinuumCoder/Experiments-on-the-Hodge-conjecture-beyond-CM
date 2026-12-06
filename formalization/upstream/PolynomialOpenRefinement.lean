import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! A regular function nonzero at a specified point is invertible after a smaller principal refinement. -/

namespace MumfordUpstream

open Polynomial

noncomputable section

set_option maxHeartbeats 1300000

variable {K : Type} [Field K]

def polynomialOpenEval (d : K[X]) (t : K) (h : d.eval t ≠ 0) : Localization.Away d →+* K :=
  IsLocalization.Away.lift (S := Localization.Away d) (g := Polynomial.evalRingHom t) d (isUnit_iff_ne_zero.mpr h)

@[simp] theorem polynomialOpenEval_algebraMap (d : K[X]) (t : K) (h : d.eval t ≠ 0) (a : K[X]) :
    polynomialOpenEval d t h (algebraMap K[X] (Localization.Away d) a) = a.eval t :=
  IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr h) a

private theorem factor_isUnit (d a : K[X]) : IsUnit (algebraMap K[X] (Localization.Away (d * a)) d) ∧
    IsUnit (algebraMap K[X] (Localization.Away (d * a)) a) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (d * a)) (d * a)
  rw [map_mul] at h
  exact ⟨isUnit_of_mul_isUnit_left h,isUnit_of_mul_isUnit_right h⟩

def polynomialOpenRefine (d a : K[X]) : Localization.Away d →+* Localization.Away (d * a) :=
  IsLocalization.Away.lift d (factor_isUnit d a).1

@[simp] theorem polynomialOpenRefine_algebraMap (d a b : K[X]) :
    polynomialOpenRefine d a (algebraMap K[X] (Localization.Away d) b) =
      algebraMap K[X] (Localization.Away (d * a)) b :=
  IsLocalization.Away.lift_eq d (factor_isUnit d a).1 b

theorem polynomialOpenRefine_evaluation (d a : K[X]) (t : K) (hd : d.eval t ≠ 0) (hda : (d * a).eval t ≠ 0)
    (x : Localization.Away d) :
    polynomialOpenEval (d * a) t hda (polynomialOpenRefine d a x) = polynomialOpenEval d t hd x := by
  have h : (polynomialOpenEval (d * a) t hda).comp (polynomialOpenRefine d a) = polynomialOpenEval d t hd := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro b
    change polynomialOpenEval (d * a) t hda (polynomialOpenRefine d a (algebraMap K[X] (Localization.Away d) b)) =
      polynomialOpenEval d t hd (algebraMap K[X] (Localization.Away d) b)
    rw [polynomialOpenRefine_algebraMap,polynomialOpenEval_algebraMap,polynomialOpenEval_algebraMap]
  exact RingHom.congr_fun h x

/-- The smaller principal open still contains the specified point. -/
theorem exists_refinement_inverting_regularFunction (d : K[X]) (t : K) (hd : d.eval t ≠ 0)
    (x : Localization.Away d) (hx : polynomialOpenEval d t hd x ≠ 0) :
    ∃ a : K[X], a.eval t ≠ 0 ∧ IsUnit (polynomialOpenRefine d a x) := by
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj d x
  have hVal := congrArg (polynomialOpenEval d t hd) h
  rw [map_mul,map_pow,polynomialOpenEval_algebraMap,polynomialOpenEval_algebraMap] at hVal
  refine ⟨a,hVal ▸ mul_ne_zero hx (pow_ne_zero n hd),?_⟩
  have hLift := congrArg (polynomialOpenRefine d a) h
  rw [map_mul,map_pow,polynomialOpenRefine_algebraMap,polynomialOpenRefine_algebraMap] at hLift
  exact isUnit_of_mul_isUnit_left (hLift.symm ▸ (factor_isUnit d a).2)

theorem polynomialOpenFactor_ne_zero (d a : K[X]) (t : K) (h : (d * a).eval t ≠ 0) : d.eval t ≠ 0 := by
  rw [eval_mul] at h
  exact left_ne_zero_of_mul h

theorem exists_refinement_inverting_on_open (d : K[X]) (x : Localization.Away d)
    (hx : ∀ (t : K) (ht : d.eval t ≠ 0), polynomialOpenEval d t ht x ≠ 0) :
    ∃ a : K[X], (∀ t, (d * a).eval t ≠ 0 ↔ d.eval t ≠ 0) ∧ IsUnit (polynomialOpenRefine d a x) := by
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj d x
  refine ⟨a,?_,?_⟩
  · intro t
    refine ⟨polynomialOpenFactor_ne_zero d a t,fun ht => ?_⟩
    have hVal := congrArg (polynomialOpenEval d t ht) h
    rw [map_mul,map_pow,polynomialOpenEval_algebraMap,polynomialOpenEval_algebraMap] at hVal
    rw [eval_mul,← hVal]
    exact mul_ne_zero ht (mul_ne_zero (hx t ht) (pow_ne_zero n ht))
  · have hLift := congrArg (polynomialOpenRefine d a) h
    rw [map_mul,map_pow,polynomialOpenRefine_algebraMap,polynomialOpenRefine_algebraMap] at hLift
    exact isUnit_of_mul_isUnit_left (hLift.symm ▸ (factor_isUnit d a).2)

/-- Extend a scalar-compatible map to an away localization on a single
smaller principal open containing the selected parameter. -/
theorem exists_polynomialOpen_lift_away {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (u : A) [IsLocalization.Away u B]
    (d : K[X])
    (f : A →+* Localization.Away d) (p : ∀ t : K, d.eval t ≠ 0 → B →+* K)
    (hf : ∀ (t : K) (ht : d.eval t ≠ 0), (polynomialOpenEval d t ht).comp f = (p t ht).comp (algebraMap A B)) :
    ∃ a : K[X], (∀ t, (d * a).eval t ≠ 0 ↔ d.eval t ≠ 0) ∧
      ∃ g : B →+* Localization.Away (d * a),
        g.comp (algebraMap A B) = (polynomialOpenRefine d a).comp f ∧
        ∀ (t : K) (ht : (d * a).eval t ≠ 0),
          (polynomialOpenEval (d * a) t ht).comp g = p t (polynomialOpenFactor_ne_zero d a t ht) := by
  have hx (t : K) (ht : d.eval t ≠ 0) : polynomialOpenEval d t ht (f u) ≠ 0 := by
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := B) u).map (p t ht)
    change ((polynomialOpenEval d t ht).comp f) u ≠ 0
    rw [RingHom.congr_fun (hf t ht) u]
    exact isUnit_iff_ne_zero.mp hu
  obtain ⟨a,ha,hUnit⟩ := exists_refinement_inverting_on_open d (f u) hx
  let f' := (polynomialOpenRefine d a).comp f
  let g := IsLocalization.Away.lift (S := B) (g := f') u hUnit
  have hG (x : A) : g (algebraMap A B x) = f' x := IsLocalization.Away.lift_eq u hUnit x
  refine ⟨a,ha,g,RingHom.ext hG,?_⟩
  intro t ht
  apply IsLocalization.ringHom_ext (Submonoid.powers u)
  ext x
  change polynomialOpenEval (d * a) t ht (g (algebraMap A B x)) = p t _ (algebraMap A B x)
  rw [hG]
  let hd := polynomialOpenFactor_ne_zero d a t ht
  exact (polynomialOpenRefine_evaluation d a t hd ht (f x)).trans (RingHom.congr_fun (hf t hd) x)

theorem polynomialOpenEval_jointly_injective [Infinite K] {d : K[X]} (hd : d ≠ 0)
    {x y : Localization.Away d} (h : ∀ (t : K) (ht : d.eval t ≠ 0), polynomialOpenEval d t ht x =
      polynomialOpenEval d t ht y) : x = y := by
  obtain ⟨n,a,hRep⟩ := IsLocalization.Away.surj d (x - y)
  have hP : d * a = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_zero]
    by_cases hD : d.eval t = 0
    · rw [hD,zero_mul]
    · have he := congrArg (polynomialOpenEval d t hD) hRep
      rw [map_mul,map_sub,map_pow,polynomialOpenEval_algebraMap,polynomialOpenEval_algebraMap,h t hD,sub_self,zero_mul] at he
      rw [← he,mul_zero]
  have hA : a = 0 := (mul_eq_zero.mp hP).resolve_left hd
  rw [hA,map_zero] at hRep
  obtain ⟨u,hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).pow n
  apply sub_eq_zero.mp
  have hInv : (algebraMap K[X] (Localization.Away d) d) ^ n * ↑u⁻¹ = 1 := by
    rw [← hu,Units.mul_inv]
  calc
    x - y = (x - y) * 1 := (mul_one _).symm
    _ = ((x - y) * (algebraMap K[X] (Localization.Away d) d) ^ n) * ↑u⁻¹ := by
      rw [mul_assoc,hInv]
    _ = 0 := by rw [hRep,zero_mul]

/-- A finite list of polynomial fractions gives actual elements of one
polynomial localization. Its open retains every point where all input denominators are nonzero. -/
theorem exists_polynomialOpen_fractions {J : Type} [Fintype J]
    (d : K[X]) (P Q : J → K[X]) :
    ∃ e : K[X], (∀ t, e.eval t ≠ 0 ↔ d.eval t ≠ 0 ∧ ∀ j, (Q j).eval t ≠ 0) ∧
      ∃ x : J → Localization.Away e, ∀ t (ht : e.eval t ≠ 0) j,
        polynomialOpenEval e t ht (x j) = (P j).eval t / (Q j).eval t := by
  classical
  let e := d * ∏ j, Q j
  let m := algebraMap K[X] (Localization.Away e)
  have hE := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e
  have hProduct : IsUnit (∏ j, m (Q j)) := by
    have h₀ : IsUnit (m d * m (∏ j, Q j)) := (m.map_mul _ _) ▸ hE
    simpa only [map_prod] using isUnit_of_mul_isUnit_right h₀
  have hUnit (j : J) : IsUnit (m (Q j)) := by
    have h := Finset.mul_prod_erase (Finset.univ : Finset J) (fun j => m (Q j)) (Finset.mem_univ j)
    exact isUnit_of_mul_isUnit_left (h.symm ▸ hProduct)
  let x (j : J) := m (P j) * ↑((hUnit j).unit⁻¹)
  refine ⟨e,?_,x,?_⟩
  · intro t
    have h : (∏ j, Q j).eval t = ∏ j, (Q j).eval t := map_prod (Polynomial.evalRingHom t) _ _
    simp only [e,eval_mul,h,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
  · intro t ht j
    let k := polynomialOpenEval e t ht
    have h₁ : k (x j) * (Q j).eval t = (P j).eval t := by
      rw [← polynomialOpenEval_algebraMap e t ht (Q j), ← k.map_mul]
      change k (m (P j) * ↑((hUnit j).unit⁻¹) * m (Q j)) = _
      have hInv : ↑((hUnit j).unit⁻¹) * m (Q j) = 1 :=
        (congrArg (fun z => (↑((hUnit j).unit⁻¹) : Localization.Away e) * z)
          (hUnit j).unit_spec).symm.trans (Units.inv_mul _)
      rw [mul_assoc,hInv,mul_one]
      exact polynomialOpenEval_algebraMap e t ht (P j)
    have h₂ : (Q j).eval t ≠ 0 := by
      rw [← polynomialOpenEval_algebraMap e t ht (Q j)]
      exact ((hUnit j).map k).ne_zero
    exact (eq_div_iff h₂).mpr h₁

#print axioms polynomialOpenRefine_evaluation
#print axioms exists_refinement_inverting_regularFunction
#print axioms exists_polynomialOpen_lift_away
#print axioms polynomialOpenEval_jointly_injective
#print axioms exists_polynomialOpen_fractions

end
end MumfordUpstream
