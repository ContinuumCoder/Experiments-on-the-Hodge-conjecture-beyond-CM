import OAI.AlgebraicGeometry.Comparison.Betti.GermSliceDivision
import OAI.AlgebraicGeometry.Comparison.Betti.GermCoordinateEquiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Coordinate generation in the holomorphic local ring

On the two translated five-dimensional affine charts in the cubic
calculation, the coefficients of pole numerators are holomorphic
germs. Coordinate division by the last variable and induction show
that any germ vanishing at the origin is a sum of coordinate multiples.
Their derivatives identify the quotient of the maximal ideal by its
square and the covering coordinate.
-/

namespace MumfordUpstream.CubicAnalyticJets

open Filter Set
open scoped Topology
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev Coordinates (n : ℕ) := Fin n → ℂ

abbrev OriginGerm (n : ℕ) := HolomorphicGerm (0 : Coordinates n)

def originIdeal (n : ℕ) : Ideal (OriginGerm n) := RingHom.ker (valueHom 0)

@[simp] theorem mem_originIdeal {n : ℕ} {a : OriginGerm n} : a ∈ originIdeal n ↔ valueHom 0 a = 0 :=
  Iff.rfl

/-- The linear coordinate as an actual holomorphic germ. -/
def coordinate (n : ℕ) (i : Fin n) : OriginGerm n :=
  ofFunction 0 (fun v : Coordinates n => v i) isOpen_univ (mem_univ 0)
    (show DifferentiableOn ℂ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) univ from
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).differentiable.differentiableOn)

@[simp] theorem coordinate_value (n : ℕ) (i : Fin n) : valueHom 0 (coordinate n i) = 0 := rfl

private def splitLast (n : ℕ) : Coordinates (n + 1) ≃L[ℂ] (Coordinates n × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (fun i => x i.castSucc, x (Fin.last n))
      invFun := fun x => Fin.snoc x.1 x.2
      left_inv := by
        intro x
        funext i
        exact Fin.lastCases (by simp) (fun j => by simp) i
      right_inv := by
        rintro ⟨x, z⟩
        exact Prod.ext (funext fun i => by simp) (by simp)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem splitLast_zero (n : ℕ) : splitLast n 0 = (0, 0) := by
  exact (map_zero (splitLast n))

private def splitGerm (n : ℕ) : OriginGerm (n + 1) ≃+* HolomorphicGerm ((0 : Coordinates n), (0 : ℂ)) :=
  GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt (splitLast n).toEquiv
    (splitLast n).differentiable (splitLast n).symm.differentiable 0 (0, 0) (splitLast_zero n)

private def includeLower (n : ℕ) : OriginGerm n →+* OriginGerm (n + 1) :=
  (splitGerm n).symm.toRingHom.comp (GermPolynomialNe.AnalyticLocal.parameterInclusion (0 : Coordinates n) 0)

@[simp] private theorem includeLower_coordinate (n : ℕ) (i : Fin n) :
    includeLower n (coordinate n i) = coordinate (n + 1) i.castSucc := by
  apply Subtype.ext
  rw [show (includeLower n (coordinate n i)).val = ((splitGerm n).symm
    (GermPolynomialNe.AnalyticLocal.parameterInclusion (0 : Coordinates n) 0 (coordinate n i))).val from rfl]
  rw [show (splitGerm n).symm = (GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt
    (splitLast n).toEquiv (splitLast n).differentiable (splitLast n).symm.differentiable
    0 (0, 0) (splitLast_zero n)).symm from rfl, GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt_symm_val]
  rfl

@[simp] private theorem splitGerm_symm_centeredCoordinate (n : ℕ) :
    (splitGerm n).symm (GermPolynomialNe.AnalyticLocal.centeredCoordinateGerm (0 : Coordinates n) 0) =
      coordinate (n + 1) (Fin.last n) := by
  apply Subtype.ext
  change ((GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt
    (splitLast n).toEquiv (splitLast n).differentiable (splitLast n).symm.differentiable
    0 (0, 0) (splitLast_zero n)).symm _).val = _
  rw [GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt_symm_val,
    GermPolynomialNe.AnalyticLocal.centeredCoordinateGerm_val]
  change ((fun x : Coordinates (n + 1) => x (Fin.last n) - 0 : Coordinates (n + 1) → ℂ) :
    Germ (𝓝 (0 : Coordinates (n + 1))) ℂ) = _
  simp only [sub_zero]
  rfl

private theorem splitGerm_value (n : ℕ) (a : OriginGerm (n + 1)) :
    valueHom ((0 : Coordinates n), (0 : ℂ)) (splitGerm n a) = valueHom 0 a := by
  have h : valueHom 0 ((splitGerm n).symm (splitGerm n a)) =
      valueHom ((0 : Coordinates n), (0 : ℂ)) (splitGerm n a) := by
    change Germ.value (((splitGerm n).symm _).val) = Germ.value (splitGerm n a).val
    change Germ.value (((GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt (splitLast n).toEquiv
      (splitLast n).differentiable (splitLast n).symm.differentiable 0 (0, 0) (splitLast_zero n)).symm
        (splitGerm n a)).val) = _
    rw [GermCoordinateEquiv.AnalyticLocal.holomorphicGermEquivAt_symm_val]
    obtain ⟨f, hf, -⟩ := (splitGerm n a).property
    rw [← hf]
    change f (splitLast n 0) = f (0, 0)
    exact congrArg f (splitLast_zero n)
  simpa using h.symm

/-- A holomorphic germ vanishing at the origin is a sum of coordinate
multiples, with holomorphic germs as coefficients. -/
theorem exists_sum_coordinates {n : ℕ} (a : OriginGerm n) (ha : a ∈ originIdeal n) :
    ∃ b : Fin n → OriginGerm n, a = ∑ i, coordinate n i * b i := by
  induction n with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      obtain ⟨f, hf, -⟩ := a.property
      apply Subtype.ext
      have haz : f 0 = 0 := by
        change Germ.value a.val = 0 at ha
        rw [← hf] at ha
        exact ha
      rw [← hf, Fin.sum_univ_zero]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun x => by rw [Subsingleton.elim x 0]; exact haz)
  | succ n ih =>
      let g := splitGerm n a
      let s := GermPolynomialNe.AnalyticLocal.sliceEvaluation (0 : Coordinates n) 0 g
      have hs : s ∈ originIdeal n := by
        change valueHom 0 s = 0
        have hv := Holomorphic.GermMaps.AnalyticLocal.holomorphicComposition_value
          (fun y : Coordinates n => (y, (0 : ℂ))) (differentiable_id.prodMk (differentiable_const 0)) 0 g
        exact hv.trans ((splitGerm_value n a).trans ha)
      obtain ⟨c, hc⟩ := ih s hs
      obtain ⟨d, hd⟩ := GermSliceDivision.AnalyticLocal.germ_coordinate_division (0 : Coordinates n) 0 g
      have he := congrArg (splitGerm n).symm hd
      simp only [map_add, map_mul, splitGerm_symm_centeredCoordinate, g, RingEquiv.symm_apply_apply] at he
      change a = includeLower n s + coordinate (n + 1) (Fin.last n) * (splitGerm n).symm d at he
      refine ⟨Fin.snoc (fun i => includeLower n (c i)) ((splitGerm n).symm d), ?_⟩
      rw [Fin.sum_univ_castSucc, he, hc, map_sum]
      simp [map_mul]

theorem originIdeal_eq_maximalIdeal (n : ℕ) : originIdeal n = IsLocalRing.maximalIdeal (OriginGerm n) := by
  ext a
  change valueHom 0 a = 0 ↔ ¬ IsUnit a
  rw [isUnit_iff_value_ne_zero, not_ne_iff]

@[simp] theorem valueHom_algebraMap (n : ℕ) (c : ℂ) : valueHom 0 (algebraMap ℂ (OriginGerm n) c) = c := rfl

/-- The directional derivative of a holomorphic germ, evaluated at its base point. -/
def coordinateDerivative {n : ℕ} (i : Fin n) (a : OriginGerm n) : ℂ :=
  a.val.liftOn (fun f => fderiv ℂ f (0 : Coordinates n) (Pi.single i 1))
    (fun _ _ h => congrArg (fun d : Coordinates n →L[ℂ] ℂ => d (Pi.single i 1)) h.fderiv_eq)

private theorem derivative_eq_of_rep {n : ℕ} (i : Fin n) {a : OriginGerm n} {f : Coordinates n → ℂ}
    (hf : a.val = (f : Germ (𝓝 (0 : Coordinates n)) ℂ)) :
    coordinateDerivative i a = fderiv ℂ f (0 : Coordinates n) (Pi.single i 1) := by
  unfold coordinateDerivative
  rw [hf]
  rfl

@[simp] theorem coordinateDerivative_const {n : ℕ} (i : Fin n) (c : ℂ) :
    coordinateDerivative i (algebraMap ℂ (OriginGerm n) c) = 0 := by
  rw [derivative_eq_of_rep i (f := fun _ => c) rfl, fderiv_const_apply, zero_apply]

@[simp] theorem coordinateDerivative_add {n : ℕ} (i : Fin n) (a b : OriginGerm n) :
    coordinateDerivative i (a + b) = coordinateDerivative i a + coordinateDerivative i b := by
  obtain ⟨f, hf, U, hU, hxU, hd⟩ := a.property
  obtain ⟨g, hg, V, hV, hxV, he⟩ := b.property
  have hab : (a + b).val = ((f + g : Coordinates n → ℂ) : Germ (𝓝 (0 : Coordinates n)) ℂ) := by
    change a.val + b.val = _
    rw [← hf, ← hg]
    rfl
  rw [derivative_eq_of_rep i hab, derivative_eq_of_rep i hf.symm, derivative_eq_of_rep i hg.symm]
  exact congrArg (fun L : Coordinates n →L[ℂ] ℂ => L (Pi.single i 1))
    (fderiv_add (hd.differentiableAt (hU.mem_nhds hxU)) (he.differentiableAt (hV.mem_nhds hxV)))

theorem coordinateDerivative_mul {n : ℕ} (i : Fin n) (a b : OriginGerm n) :
    coordinateDerivative i (a * b) = valueHom 0 a * coordinateDerivative i b +
      valueHom 0 b * coordinateDerivative i a := by
  obtain ⟨f, hf, U, hU, hxU, hd⟩ := a.property
  obtain ⟨g, hg, V, hV, hxV, he⟩ := b.property
  have hab : (a * b).val = ((f * g : Coordinates n → ℂ) : Germ (𝓝 (0 : Coordinates n)) ℂ) := by
    change a.val * b.val = _
    rw [← hf, ← hg]
    rfl
  have ha : valueHom 0 a = f 0 := by
    change Germ.value a.val = f 0
    rw [← hf]
    rfl
  have hb : valueHom 0 b = g 0 := by
    change Germ.value b.val = g 0
    rw [← hg]
    rfl
  rw [derivative_eq_of_rep i hab, derivative_eq_of_rep i hf.symm, derivative_eq_of_rep i hg.symm, ha, hb]
  exact congrArg (fun L : Coordinates n →L[ℂ] ℂ => L (Pi.single i 1))
    (fderiv_mul (hd.differentiableAt (hU.mem_nhds hxU)) (he.differentiableAt (hV.mem_nhds hxV)))

@[simp] theorem coordinateDerivative_coordinate {n : ℕ} (i j : Fin n) :
    coordinateDerivative i (coordinate n j) = if i = j then 1 else 0 := by
  let L : Coordinates n →L[ℂ] ℂ := ContinuousLinearMap.proj j
  change coordinateDerivative i (coordinate n j) = _
  rw [derivative_eq_of_rep i (f := L) rfl, L.fderiv]
  change (Pi.single (M := fun _ : Fin n => ℂ) i (1 : ℂ)) j = _
  by_cases h : i = j <;> simp [h, Ne.symm]

private def coordinateDerivativeLinear {n : ℕ} (i : Fin n) : OriginGerm n →ₗ[ℂ] ℂ where
  toFun := coordinateDerivative i
  map_add' := coordinateDerivative_add i
  map_smul' c a := by
    rw [Algebra.smul_def, coordinateDerivative_mul, coordinateDerivative_const, mul_zero, add_zero,
      valueHom_algebraMap, smul_eq_mul, RingHom.id_apply]

/-- In the holomorphic local ring, a germ with all first derivatives
and its value zero lies in the square of the maximal ideal. -/
theorem mem_originIdeal_sq_iff {n : ℕ} (a : OriginGerm n) :
    a ∈ (originIdeal n) ^ 2 ↔ a ∈ originIdeal n ∧ ∀ i, coordinateDerivative i a = 0 := by
  let m := originIdeal n
  let J : Ideal (OriginGerm n) :=
    { carrier := {g | g ∈ m ∧ ∀ i, coordinateDerivative i g = 0}
      zero_mem' := ⟨m.zero_mem, fun i => map_zero (coordinateDerivativeLinear i)⟩
      add_mem' := by
        rintro g₀ g₁ ⟨h₀, d₀⟩ ⟨h₁, d₁⟩
        exact ⟨m.add_mem h₀ h₁, fun i => by simp [d₀ i, d₁ i]⟩
      smul_mem' := by
        rintro r g ⟨hm, hd⟩
        refine ⟨m.mul_mem_left _ hm, fun i => ?_⟩
        change coordinateDerivative i (r * g) = 0
        rw [coordinateDerivative_mul, hd i, (mem_originIdeal.mp hm), mul_zero, zero_mul, add_zero] }
  constructor
  · have h : m ^ 2 ≤ J := by
      rw [pow_two, Ideal.mul_le]
      intro p hp q hq
      exact ⟨m.mul_mem_right _ hp, fun i => by
        simp [coordinateDerivative_mul, mem_originIdeal.mp hp, mem_originIdeal.mp hq]⟩
    exact fun ha => h ha
  · rintro ⟨ha, hd⟩
    obtain ⟨b, hb⟩ := exists_sum_coordinates a ha
    have hb0 (i : Fin n) : b i ∈ m := by
      have e : coordinateDerivative i a = ∑ j, coordinateDerivative i (coordinate n j * b j) := by
        change coordinateDerivativeLinear i a = ∑ j, coordinateDerivativeLinear i (coordinate n j * b j)
        rw [← map_sum, ← hb]
      rw [hd i] at e
      simp only [coordinateDerivative_mul, coordinate_value, zero_mul, zero_add, coordinateDerivative_coordinate,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
      exact mem_originIdeal.mpr e.symm
    rw [hb, pow_two]
    exact (m * m).sum_mem (fun i _ => Ideal.mul_mem_mul (mem_originIdeal.mpr (coordinate_value n i)) (hb0 i))

/-- In the original five coordinates, the point conditions are the four
partial derivatives in directions other than the covering coordinate. -/
theorem mem_analyticPointIdeal_iff (a : OriginGerm 5) :
    a ∈ (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2) ↔
      a ∈ originIdeal 5 ∧ ∀ i : Fin 4, coordinateDerivative i.castSucc a = 0 := by
  let z := coordinate 5 (Fin.last 4)
  let m := originIdeal 5
  have hz : z ∈ m := mem_originIdeal.mpr (coordinate_value 5 _)
  constructor
  · intro h
    obtain ⟨b, c, hc, habc⟩ := Ideal.mem_span_singleton_sup.mp h
    obtain ⟨hcm, hcd⟩ := (mem_originIdeal_sq_iff c).mp hc
    rw [← habc]
    refine ⟨m.add_mem (m.mul_mem_left b hz) hcm, fun i => ?_⟩
    simp only [coordinateDerivative_add, coordinateDerivative_mul, coordinateDerivative_coordinate,
      coordinate_value, ite_eq_right (Fin.castSucc_ne_last i), mul_zero, zero_mul, hcd, add_zero]
  · rintro ⟨ha, hda⟩
    let b := algebraMap ℂ (OriginGerm 5) (coordinateDerivative (Fin.last 4) a)
    let u := a - b * z
    have hu : u ∈ m := m.sub_mem ha (m.mul_mem_left b hz)
    have hud (i : Fin 5) : coordinateDerivative i u = 0 := by
      change coordinateDerivativeLinear i (a - b * z) = 0
      rw [map_sub]
      change coordinateDerivative i a - coordinateDerivative i (b * z) = 0
      rw [coordinateDerivative_mul]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [b, z]
      · simp only [b, z, coordinate_value, zero_mul, add_zero, coordinateDerivative_coordinate,
          ite_eq_right (Fin.castSucc_ne_last j), mul_zero, hda, sub_zero]
    refine Ideal.mem_span_singleton_sup.mpr ⟨b, u, (mem_originIdeal_sq_iff u).mpr ⟨hu, hud⟩, ?_⟩
    change b * z + (a - b * z) = a
    ring

def pointJetKernel : Submodule ℂ (originIdeal 5) :=
  (((Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2) : Ideal (OriginGerm 5)).restrictScalars ℂ).comap
    ((originIdeal 5).subtype.restrictScalars ℂ)

/-- Value is already zero on the maximal ideal, leaving the four relevant
partial derivatives. -/
def pointJet : originIdeal 5 →ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearMap.pi (fun i => (coordinateDerivativeLinear i.castSucc).comp ((originIdeal 5).subtype.restrictScalars ℂ))

theorem pointJet_ker : pointJet.ker = pointJetKernel := by
  ext a
  rw [LinearMap.mem_ker]
  change (fun i : Fin 4 => coordinateDerivative i.castSucc a.val) = 0 ↔
    a.val ∈ (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2)
  rw [mem_analyticPointIdeal_iff]
  exact ⟨fun h => ⟨a.property, fun i => congrFun h i⟩, fun h => funext h.2⟩

theorem pointJet_surjective : Function.Surjective pointJet := by
  intro w
  let b := fun i : Fin 4 => (⟨coordinate 5 i.castSucc, mem_originIdeal.mpr (coordinate_value 5 _)⟩ : originIdeal 5)
  refine ⟨∑ i, w i • b i, ?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have h (i : Fin 4) : pointJet (b i) j = if j = i then 1 else 0 := by
    change coordinateDerivative j.castSucc (coordinate 5 i.castSucc) = _
    simp only [coordinateDerivative_coordinate, Fin.castSucc_inj]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The four-dimensional point quotient in the holomorphic local ring. -/
def pointJetQuotientEquiv : (originIdeal 5 ⧸ pointJetKernel) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  (Submodule.quotEquivOfEq _ _ pointJet_ker.symm).trans (pointJet.quotKerEquivOfSurjective pointJet_surjective)

theorem pointJetQuotient_finrank : Module.finrank ℂ (originIdeal 5 ⧸ pointJetKernel) = 4 := by
  simpa using pointJetQuotientEquiv.finrank_eq

def polynomialGerm (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] OriginGerm n :=
  MvPolynomial.aeval (coordinate n)

theorem polynomialGerm_germ {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    (polynomialGerm n p).val = ((fun x : Coordinates n => MvPolynomial.eval x p) : Germ (𝓝 (0 : Coordinates n)) ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      rw [show polynomialGerm n (MvPolynomial.C c) = algebraMap ℂ (OriginGerm n) c from MvPolynomial.aeval_C _ _]
      simp only [MvPolynomial.eval_C]
      rfl
  | add p q hp hq =>
      rw [map_add]
      change (polynomialGerm n p).val + (polynomialGerm n q).val = _
      rw [hp, hq, ← Germ.coe_add]
      apply congrArg (fun f : Coordinates n → ℂ => (f : Germ (𝓝 (0 : Coordinates n)) ℂ))
      funext x
      exact (map_add (MvPolynomial.eval x) p q).symm
  | mul_X p i hp =>
      rw [map_mul, show polynomialGerm n (MvPolynomial.X i) = coordinate n i from MvPolynomial.aeval_X _ _]
      change (polynomialGerm n p).val * ((fun x : Coordinates n => x i) : Germ (𝓝 (0 : Coordinates n)) ℂ) = _
      rw [hp, ← Germ.coe_mul]
      apply congrArg (fun f : Coordinates n → ℂ => (f : Germ (𝓝 (0 : Coordinates n)) ℂ))
      funext x
      simp [map_mul]

theorem polynomialGerm_value {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    valueHom 0 (polynomialGerm n p) = MvPolynomial.eval (0 : Coordinates n) p := by
  let v : OriginGerm n →ₐ[ℂ] ℂ := { __ := valueHom 0, commutes' := valueHom_algebraMap n }
  have h : v.comp (polynomialGerm n) = MvPolynomial.aeval (0 : Coordinates n) := by
    ext i
    simp [v, polynomialGerm]
  change (v.comp (polynomialGerm n)) p = _
  rw [h]
  rfl

/-- Polynomial representatives give precisely the original partial
derivatives when mapped to the analytic local ring. -/
theorem polynomialGerm_derivative {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    coordinateDerivative i (polynomialGerm n p) =
      MvPolynomial.eval (0 : Coordinates n) (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polynomialGerm]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
      have h (q : MvPolynomial (Fin n) ℂ) : valueHom 0 (polynomialGerm n q) = MvPolynomial.eval (0 : Coordinates n) q :=
        polynomialGerm_value q
      rw [map_mul, coordinateDerivative_mul, hp, h, MvPolynomial.pderiv_mul]
      have he : polynomialGerm n (MvPolynomial.X j) = coordinate n j := MvPolynomial.aeval_X _ _
      rw [he, coordinate_value, coordinateDerivative_coordinate]
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]

theorem polynomialGerm_mem_analyticPointIdeal (p : MvPolynomial (Fin 5) ℂ) :
    polynomialGerm 5 p ∈ (Ideal.span {coordinate 5 (Fin.last 4)} ⊔ (originIdeal 5) ^ 2) ↔
      MvPolynomial.eval (0 : Coordinates 5) p = 0 ∧ ∀ i : Fin 4,
        MvPolynomial.eval (0 : Coordinates 5) (MvPolynomial.pderiv i.castSucc p) = 0 := by
  simp only [mem_analyticPointIdeal_iff, mem_originIdeal, polynomialGerm_value, polynomialGerm_derivative]

#print axioms exists_sum_coordinates
#print axioms mem_analyticPointIdeal_iff
#print axioms pointJetQuotient_finrank
#print axioms polynomialGerm_mem_analyticPointIdeal

end

end MumfordUpstream.CubicAnalyticJets
