import OAI.AlgebraicTopology.Kunneth.WedgeAlgebra
import OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Exterior multiplication by a one-form, expressed using the symbol of
the ordinary exterior derivative and its existing product rule. -/

namespace Mumford.Betti

open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.FinAlternatingProduct.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeAlgebra.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeAlternating.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeLeibniz.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500

private theorem extDeriv_linear_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (ξ : E →L[ℝ] ℝ) (a : FormValue E n) (x : E) :
    extDeriv (ξ.smulRight a) x = exteriorDifferentialSymbol n ξ a := by
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (ξ.smulRight a) x) = _
  rw [ContinuousLinearMap.fderiv]
  rfl

theorem exteriorDifferentialSymbol_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (ξ : E →L[ℝ] ℝ) (a : FormValue E p) (b : FormValue E q) :
    exteriorDifferentialSymbol (p + q) ξ (covectorWedge a b) =
      covectorDegreeCast (Nat.add_right_comm p 1 q) (covectorWedge (exteriorDifferentialSymbol p ξ a) b) := by
  let L := ξ.smulRight a
  have hprod : (fun y => covectorWedge (L y) b) = (ξ.smulRight (covectorWedge a b) : E → _) := by
    funext y
    change covectorWedge (ξ y • a) b = ξ y • covectorWedge a b
    exact covectorWedge_smul_left (ξ y : ℂ) a b
  have hb : extDeriv (fun _ : E => b) (0 : E) = 0 := by
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (Function.const E b) 0) = 0
    rw [fderiv_const]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ)
  have he := extDeriv_covectorWedge_of_right_closed L (fun _ => b) 0 L.contDiff.contDiffAt contDiffAt_const hb
  rw [show (fun y => covectorWedge (L y) ((fun _ : E => b) y)) = ξ.smulRight (covectorWedge a b) from hprod,
    extDeriv_linear_smul] at he
  exact he.trans (congrArg (fun z => covectorDegreeCast (Nat.add_right_comm p 1 q) (covectorWedge z b))
    (extDeriv_linear_smul ξ a 0))

private def covectorUnit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : FormValue E 0 :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1

private theorem covectorWedge_unit_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : FormValue E n) :
    covectorDegreeCast (Nat.zero_add n) (covectorWedge (covectorUnit E) a) = a := by
  ext v
  rw [covectorDegreeCast_apply, covectorWedge_eq_alternatingSum]
  let e : Fin n ≃ Fin (0 + n) := finCongr (Nat.zero_add n).symm
  have hf : finBlockProduct (covectorUnit E) a = fun w => a (w ∘ e) := by
    funext w
    simp only [finBlockProduct, covectorUnit, ContinuousAlternatingMap.constOfIsEmpty_apply, one_mul]
    congr 1
    funext j
    exact congrArg w (Fin.ext (Nat.zero_add _))
  rw [hf, alternatingSum_reindex, alternatingSum_of_alternating]
  have hv : (fun i => v (Fin.cast (Nat.zero_add n) i)) ∘ e = v := by
    funext i
    rfl
  rw [hv, Fintype.card_fin, Nat.factorial_zero, Nat.cast_one, one_mul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

private def realOneForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) : FormValue E 1 := exteriorDifferentialSymbol 0 ξ (covectorUnit E)

private theorem realOneForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) (v : Fin 1 → E) : realOneForm ξ v = (ξ (v 0) : ℂ) := by
  simp [realOneForm, exteriorDifferentialSymbol_apply, covectorUnit, Complex.real_smul]

private theorem exteriorDifferentialSymbol_one_eq_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) (a : FormValue E 1) :
    exteriorDifferentialSymbol 1 ξ a = covectorWedge (realOneForm ξ) a := by
  have h : covectorWedge (covectorUnit E) a = a := covectorWedge_unit_left a
  exact (congrArg (exteriorDifferentialSymbol 1 ξ) h).symm.trans (exteriorDifferentialSymbol_wedge ξ (covectorUnit E) a)

/-- The real covector obtained by inserting a vector in a real two-form. -/
def realTwoFormContraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : FormValue E 2) (u : E) : E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (b.curryLeft u))

theorem realTwoFormContraction_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : FormValue E 2) (u v : E) : realTwoFormContraction b u v = (b ![u, v]).re := by
  let e : (E →L[ℝ] ℂ) ≃ₗᵢ[ℝ] FormValue E 1 := ContinuousAlternatingMap.ofSubsingletonLIE 0
  have h := congrArg (fun a : FormValue E 1 => a ![v]) (e.apply_symm_apply (b.curryLeft u))
  change e.symm (b.curryLeft u) v = b (Matrix.vecCons u ![v]) at h
  have hv : Matrix.vecCons u ![v] = ![u, v] := by ext j; fin_cases j <;> rfl
  rw [hv] at h
  exact congrArg Complex.re h

private theorem realTwoFormContraction_generator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ η : E →L[ℝ] ℝ) (u : E) :
    realTwoFormContraction (exteriorDifferentialSymbol 1 ξ (realOneForm η)) u = ξ u • η - η u • ξ := by
  ext v
  rw [realTwoFormContraction_eval, exteriorDifferentialSymbol_apply, Fin.sum_univ_two]
  have h₀ : ((0 : Fin 2).removeNth (![u, v] : Fin 2 → E)) 0 = v := rfl
  have h₁ : ((1 : Fin 2).removeNth (![u, v] : Fin 2 → E)) 0 = u := rfl
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, realOneForm_apply, h₀, h₁, Complex.real_smul,
    Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem realOneForm_realTwoFormContraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : FormValue E 2) (u : E) (hb : ∀ v, (b v).im = 0) :
    realOneForm (realTwoFormContraction b u) = b.curryLeft u := by
  ext v
  rw [realOneForm_apply, realTwoFormContraction_eval]
  have hv : Matrix.vecCons u v = ![u, v 0] := by ext j; fin_cases j <;> rfl
  change (((b ![u, v 0]).re : ℝ) : ℂ) = b (Matrix.vecCons u v)
  rw [hv]
  exact Complex.ext rfl (by simp [hb])

private theorem degreeCast_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} (hab : a = b) (hbc : b = c) (x : FormValue E a) :
    covectorDegreeCast hbc (covectorDegreeCast hab x) = covectorDegreeCast (hab.trans hbc) x := by
  subst b
  subst c
  simp

private theorem exteriorSymbol_degreeCast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (h : m = n) (ξ : E →L[ℝ] ℝ) (a : FormValue E m) :
    covectorDegreeCast (congrArg (· + 1) h) (exteriorDifferentialSymbol m ξ a) =
      exteriorDifferentialSymbol n ξ (covectorDegreeCast h a) := by
  subst n
  rfl

private theorem exteriorDifferentialSymbol_eq_castWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (ξ : E →L[ℝ] ℝ) (a : FormValue E n) :
    exteriorDifferentialSymbol n ξ a = covectorDegreeCast (Nat.add_comm 1 n) (covectorWedge (realOneForm ξ) a) := by
  have he := exteriorSymbol_degreeCast (Nat.zero_add n) ξ (covectorWedge (covectorUnit E) a)
  rw [covectorWedge_unit_left, exteriorDifferentialSymbol_wedge, degreeCast_trans] at he
  exact he.symm

private theorem wedge_twoGenerator_eq_doubleSymbol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ η : E →L[ℝ] ℝ) (n : ℕ) (a : FormValue E n) :
    covectorDegreeCast (Nat.add_comm 2 n) (covectorWedge (exteriorDifferentialSymbol 1 ξ (realOneForm η)) a) =
      exteriorDifferentialSymbol (n+1) ξ (exteriorDifferentialSymbol n η a) := by
  rw [exteriorDifferentialSymbol_eq_castWedge n η a]
  rw [← exteriorSymbol_degreeCast, exteriorDifferentialSymbol_wedge, degreeCast_trans]

private theorem realTwoForm_eq_sum_generators {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]
    (B : Module.Basis ι ℝ E) (b : FormValue E 2) (hb : ∀ v, (b v).im = 0) :
    b = (1 / 2 : ℝ) • ∑ i, exteriorDifferentialSymbol 1 (B.coord i).toContinuousLinearMap
      (realOneForm (realTwoFormContraction b (B i))) := by
  let alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := 1)
  have h := congrArg alt (derivative_basis_expansion B 1 b.curryLeft)
  rw [map_sum] at h
  have h₀ : alt b.curryLeft = (2 : ℝ) • b := by
    exact (ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft b).trans
      (Nat.cast_smul_eq_nsmul ℝ 2 b).symm
  have h₁ (i : ι) : alt ((B.coord i).toContinuousLinearMap.smulRight (b.curryLeft (B i))) =
      exteriorDifferentialSymbol 1 (B.coord i).toContinuousLinearMap
        (realOneForm (realTwoFormContraction b (B i))) := by
    rw [realOneForm_realTwoFormContraction b (B i) hb]
    rfl
  rw [h₀] at h
  simp only [h₁] at h
  rw [← h, smul_smul]
  norm_num

theorem wedge_realTwoForm_eq_doubleSymbol {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (B : Module.Basis ι ℝ E) (b : FormValue E 2) (n : ℕ) (a : FormValue E n)
    (hb : ∀ v, (b v).im = 0) :
    covectorDegreeCast (Nat.add_comm 2 n) (covectorWedge b a) = (1 / 2 : ℝ) • ∑ i,
      exteriorDifferentialSymbol (n+1) (B.coord i).toContinuousLinearMap
        (exteriorDifferentialSymbol n (realTwoFormContraction b (B i)) a) := by
  let W : FormValue E 2 →ₗ[ℝ] FormValue E (n+2) :=
    { toFun c := covectorDegreeCast (Nat.add_comm 2 n) (covectorWedge c a)
      map_add' c d := by rw [covectorWedge_add_left]; ext v; simp [covectorDegreeCast_apply]
      map_smul' r c := by
        have h : covectorWedge (r • c) a = r • covectorWedge c a := covectorWedge_smul_left (r : ℂ) c a
        rw [h]
        ext v
        simp [covectorDegreeCast_apply] }
  change W b = _
  conv_lhs => rw [realTwoForm_eq_sum_generators B b hb, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact wedge_twoGenerator_eq_doubleSymbol _ _ n a

private theorem exteriorDifferentialSymbol_two_eq_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) (a : FormValue E 2) :
    exteriorDifferentialSymbol 2 ξ a = covectorWedge (realOneForm ξ) a := by
  have h : covectorWedge (covectorUnit E) a = a := covectorWedge_unit_left a
  exact (congrArg (exteriorDifferentialSymbol 2 ξ) h).symm.trans (exteriorDifferentialSymbol_wedge ξ (covectorUnit E) a)

theorem exteriorDifferentialSymbol_three_eq_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) (a : FormValue E 3) :
    exteriorDifferentialSymbol 3 ξ a = covectorWedge (realOneForm ξ) a := by
  have h : covectorWedge (covectorUnit E) a = a := covectorWedge_unit_left a
  exact (congrArg (exteriorDifferentialSymbol 3 ξ) h).symm.trans (exteriorDifferentialSymbol_wedge ξ (covectorUnit E) a)

theorem exteriorDifferentialSymbol_four_eq_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) (a : FormValue E 4) :
    exteriorDifferentialSymbol 4 ξ a = covectorWedge (realOneForm ξ) a := by
  have h : covectorWedge (covectorUnit E) a = a := covectorWedge_unit_left a
  exact (congrArg (exteriorDifferentialSymbol 4 ξ) h).symm.trans (exteriorDifferentialSymbol_wedge ξ (covectorUnit E) a)

theorem covectorWedge_three_two_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : FormValue E 3) (b : FormValue E 2) : covectorWedge a b = covectorWedge b a := by
  let τ : Equiv.Perm (Fin 5) := (finRotate 5).symm ^ 2
  have hs : Equiv.Perm.sign τ = 1 := by
    rw [show τ = (finRotate 5).symm ^ 2 from rfl, map_pow, pow_two, Int.units_mul_self]
  have h₁ (i : Fin 2) : τ (Fin.castAdd 3 i) = Fin.natAdd 3 i := by fin_cases i <;> decide
  have h₂ (i : Fin 3) : τ (Fin.natAdd 2 i) = Fin.castAdd 2 i := by fin_cases i <;> decide
  have hprod : (fun w => finBlockProduct b a (w ∘ τ)) = finBlockProduct a b := by
    funext w
    simp only [finBlockProduct, Function.comp_apply, h₁, h₂]
    exact mul_comm _ _
  ext v
  rw [covectorWedge_eq_alternatingSum, covectorWedge_eq_alternatingSum]
  have h := alternatingSum_permute (finBlockProduct b a) τ v
  rw [hs, one_smul, hprod] at h
  rw [h, mul_comm (↑(3 : ℕ).factorial : ℝ) (↑(2 : ℕ).factorial : ℝ)]

theorem exteriorContraction_wedge_realTwoGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ η : E →L[ℝ] ℝ) (u : E) (a : FormValue E 3) :
    let b := exteriorDifferentialSymbol 1 ξ (realOneForm η)
    exteriorContraction 4 u (covectorWedge (p := 3) (q := 2) a b) =
      covectorWedge b (exteriorContraction 2 u a) +
        ξ u • exteriorDifferentialSymbol 3 η a - η u • exteriorDifferentialSymbol 3 ξ a := by
  intro b
  rw [covectorWedge_three_two_comm]
  have h₃ : covectorWedge b a = exteriorDifferentialSymbol 4 ξ (exteriorDifferentialSymbol 3 η a) := by
    rw [exteriorDifferentialSymbol_three_eq_wedge η a]
    exact (exteriorDifferentialSymbol_wedge ξ (realOneForm η) a).symm
  have h₂ : covectorWedge b (exteriorContraction 2 u a) =
      exteriorDifferentialSymbol 3 ξ (exteriorDifferentialSymbol 2 η (exteriorContraction 2 u a)) := by
    rw [exteriorDifferentialSymbol_two_eq_wedge η]
    exact (exteriorDifferentialSymbol_wedge ξ (realOneForm η) (exteriorContraction 2 u a)).symm
  rw [h₃, h₂, eq_sub_of_add_eq (exteriorSymbol_contraction 3 ξ u (exteriorDifferentialSymbol 3 η a)),
    eq_sub_of_add_eq (exteriorSymbol_contraction 2 η u a), map_sub, map_smul]
  abel

set_option maxHeartbeats 1800000 in
theorem exteriorContraction_wedge_realTwoForm {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (B : Module.Basis ι ℝ E) (u : E) (a : FormValue E 3) (b : FormValue E 2)
    (hb : ∀ v, (b v).im = 0) :
    exteriorContraction 4 u (covectorWedge (p := 3) (q := 2) a b) =
      covectorWedge b (exteriorContraction 2 u a) + exteriorDifferentialSymbol 3 (realTwoFormContraction b u) a := by
  let A : FormValue E 2 →ₗ[ℝ] FormValue E 5 :=
    { toFun c := covectorWedge (p := 3) (q := 2) a c
      map_add' c d := covectorWedge_add_right a c d
      map_smul' r c := covectorWedge_smul_right (r : ℂ) a c }
  let P : FormValue E 2 →ₗ[ℝ] FormValue E 4 :=
    { toFun c := covectorWedge (p := 2) (q := 2) c (exteriorContraction 2 u a)
      map_add' c d := covectorWedge_add_left c d _
      map_smul' r c := covectorWedge_smul_left (r : ℂ) c _ }
  let R : FormValue E 2 →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun c := realTwoFormContraction c u
      map_add' c d := by
        ext v
        simp only [ContinuousLinearMap.add_apply, realTwoFormContraction_eval,
          ContinuousAlternatingMap.add_apply, Complex.add_re]
      map_smul' r c := by
        ext v
        simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, realTwoFormContraction_eval,
          ContinuousAlternatingMap.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul] }
  let S := (exteriorSymbolBilinear 3).flip a
  let T := (exteriorContraction 4 u).toLinearMap.comp A - (P + S.toLinearMap.comp R)
  have hGen (ξ η : E →L[ℝ] ℝ) : T (exteriorDifferentialSymbol 1 ξ (realOneForm η)) = 0 := by
    let c := exteriorDifferentialSymbol 1 ξ (realOneForm η)
    change exteriorContraction 4 u (covectorWedge (p := 3) (q := 2) a c) -
      (covectorWedge c (exteriorContraction 2 u a) + S (realTwoFormContraction c u)) = 0
    apply sub_eq_zero.mpr
    have hR : S (realTwoFormContraction c u) =
        ξ u • exteriorDifferentialSymbol 3 η a - η u • exteriorDifferentialSymbol 3 ξ a := by
      rw [realTwoFormContraction_generator, map_sub, map_smul, map_smul]
      rfl
    rw [hR, exteriorContraction_wedge_realTwoGenerator]
    abel
  have hz : T b = 0 := by
    rw [realTwoForm_eq_sum_generators B b hb, map_smul, map_sum]
    simp only [hGen, Finset.sum_const_zero, smul_zero]
  exact sub_eq_zero.mp hz

set_option maxHeartbeats 1800000 in
theorem wedge_realTwoForm_three_eq_doubleSymbol {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (B : Module.Basis ι ℝ E) (b : FormValue E 2) (a : FormValue E 3)
    (hb : ∀ v, (b v).im = 0) :
    covectorWedge (p := 2) (q := 3) b a = (1 / 2 : ℝ) • ∑ i,
      exteriorDifferentialSymbol 4 (B.coord i).toContinuousLinearMap
        (exteriorDifferentialSymbol 3 (realTwoFormContraction b (B i)) a) := by
  let W : FormValue E 2 →ₗ[ℝ] FormValue E 5 :=
    { toFun c := covectorWedge (p := 2) (q := 3) c a
      map_add' c d := covectorWedge_add_left c d a
      map_smul' r c := covectorWedge_smul_left (r : ℂ) c a }
  change W b = _
  conv_lhs => rw [realTwoForm_eq_sum_generators B b hb, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [exteriorDifferentialSymbol_three_eq_wedge]
  exact (exteriorDifferentialSymbol_wedge (B.coord i).toContinuousLinearMap
    (realOneForm (realTwoFormContraction b (B i))) a).symm

theorem wedge_realTwoForm_one_eq_doubleSymbol {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (B : Module.Basis ι ℝ E) (b : FormValue E 2) (a : FormValue E 1)
    (hb : ∀ v, (b v).im = 0) :
    covectorWedge (p := 2) (q := 1) b a = (1 / 2 : ℝ) • ∑ i,
      exteriorDifferentialSymbol 2 (B.coord i).toContinuousLinearMap
        (exteriorDifferentialSymbol 1 (realTwoFormContraction b (B i)) a) := by
  let W : FormValue E 2 →ₗ[ℝ] FormValue E 3 :=
    { toFun c := covectorWedge (p := 2) (q := 1) c a
      map_add' c d := covectorWedge_add_left c d a
      map_smul' r c := covectorWedge_smul_left (r : ℂ) c a }
  change W b = _
  conv_lhs => rw [realTwoForm_eq_sum_generators B b hb, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [exteriorDifferentialSymbol_one_eq_wedge (realTwoFormContraction b (B i)) a]
  exact (exteriorDifferentialSymbol_wedge (B.coord i).toContinuousLinearMap
    (realOneForm (realTwoFormContraction b (B i))) a).symm

private theorem exteriorContraction_castWedge_generator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ η : E →L[ℝ] ℝ) (u : E) (n : ℕ) (a : FormValue E (n+1)) :
    let b := exteriorDifferentialSymbol 1 ξ (realOneForm η)
    exteriorContraction (n+2) u
        (covectorDegreeCast (Nat.add_comm 2 (n+1)) (covectorWedge b a)) =
      covectorDegreeCast (Nat.add_comm 2 n) (covectorWedge b (exteriorContraction n u a)) +
        ξ u • exteriorDifferentialSymbol (n+1) η a -
          η u • exteriorDifferentialSymbol (n+1) ξ a := by
  intro b
  dsimp only [b]
  rw [wedge_twoGenerator_eq_doubleSymbol, wedge_twoGenerator_eq_doubleSymbol,
    eq_sub_of_add_eq (exteriorSymbol_contraction (n+1) ξ u (exteriorDifferentialSymbol (n+1) η a)),
    eq_sub_of_add_eq (exteriorSymbol_contraction n η u a), map_sub, map_smul]
  abel

/-- Contraction with a vector passes through left multiplication by a real
two-form, with the degree-one symbol of its contraction as the correction. -/
theorem exteriorContraction_castWedge_realTwoForm {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (B : Module.Basis ι ℝ E) (u : E) (n : ℕ) (a : FormValue E (n+1)) (b : FormValue E 2)
    (hb : ∀ v, (b v).im = 0) :
    exteriorContraction (n+2) u
        (covectorDegreeCast (Nat.add_comm 2 (n+1)) (covectorWedge b a)) =
      covectorDegreeCast (Nat.add_comm 2 n) (covectorWedge b (exteriorContraction n u a)) +
        exteriorDifferentialSymbol (n+1) (realTwoFormContraction b u) a := by
  let wedgeFor {k : ℕ} (v : FormValue E k) : FormValue E 2 →ₗ[ℝ] FormValue E (k+2) :=
    { toFun c := covectorDegreeCast (Nat.add_comm 2 k) (covectorWedge c v)
      map_add' c d := by
        rw [covectorWedge_add_left]
        ext w
        simp [covectorDegreeCast_apply]
      map_smul' r c := by
        rw [show covectorWedge (r • c) v = r • covectorWedge c v from
          covectorWedge_smul_left (r : ℂ) c v]
        ext w
        simp [covectorDegreeCast_apply] }
  let R : FormValue E 2 →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun c := realTwoFormContraction c u
      map_add' c d := by
        ext v
        simp only [ContinuousLinearMap.add_apply, realTwoFormContraction_eval,
          ContinuousAlternatingMap.add_apply, Complex.add_re]
      map_smul' r c := by
        ext v
        simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, realTwoFormContraction_eval,
          ContinuousAlternatingMap.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul] }
  let S := (exteriorSymbolBilinear (n+1)).flip a
  let T := (exteriorContraction (n+2) u).toLinearMap.comp (wedgeFor a) -
    (wedgeFor (exteriorContraction n u a) + S.toLinearMap.comp R)
  have hGen (ξ η : E →L[ℝ] ℝ) : T (exteriorDifferentialSymbol 1 ξ (realOneForm η)) = 0 := by
    let c := exteriorDifferentialSymbol 1 ξ (realOneForm η)
    change exteriorContraction (n+2) u
      (covectorDegreeCast (Nat.add_comm 2 (n+1)) (covectorWedge c a)) -
        (covectorDegreeCast (Nat.add_comm 2 n) (covectorWedge c (exteriorContraction n u a)) +
          S (realTwoFormContraction c u)) = 0
    apply sub_eq_zero.mpr
    have hR : S (realTwoFormContraction c u) =
        ξ u • exteriorDifferentialSymbol (n+1) η a - η u • exteriorDifferentialSymbol (n+1) ξ a := by
      rw [realTwoFormContraction_generator, map_sub, map_smul, map_smul]
      rfl
    rw [hR, exteriorContraction_castWedge_generator]
    abel
  have hz : T b = 0 := by
    rw [realTwoForm_eq_sum_generators B b hb, map_smul, map_sum]
    simp only [hGen, Finset.sum_const_zero, smul_zero]
  exact sub_eq_zero.mp hz

theorem sum_exteriorSymbol_contraction_of_dual_expansion {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (ξ : ι → E →L[ℝ] ℝ) (u : ι → E) (h : ∀ v, ∑ i, ξ i v • u i = v)
    (n : ℕ) (a : FormValue E (n + 1)) :
    (∑ i, exteriorDifferentialSymbol n (ξ i) (exteriorContraction n (u i) a)) = ((n + 1 : ℕ) : ℝ) • a := by
  let L := a.curryLeft
  have hL : (∑ i, (ξ i).smulRight (L (u i))) = L := by
    ext v w
    have hV := congrArg L (h v)
    simp only [map_sum, map_smul] at hV
    have hw := congrArg (fun f : FormValue E n => f w) hV
    simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, sum_apply] using hw
  let alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := n)
  have hAlt := congrArg alt hL
  rw [map_sum] at hAlt
  exact hAlt.trans ((ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft a).trans
    (Nat.cast_smul_eq_nsmul ℝ (n + 1) a).symm)

#print axioms exteriorDifferentialSymbol_wedge
#print axioms covectorWedge_three_two_comm
#print axioms exteriorContraction_wedge_realTwoGenerator
#print axioms exteriorContraction_wedge_realTwoForm
#print axioms exteriorContraction_castWedge_realTwoForm
#print axioms sum_exteriorSymbol_contraction_of_dual_expansion

end
end Mumford.Betti
