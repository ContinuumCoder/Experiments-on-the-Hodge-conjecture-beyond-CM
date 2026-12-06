import MumfordUpstream.GaussianQuarticRationalNode
import MumfordUpstream.GaussianNodeSlopeCoordinates

/-! The conic over the rational parameter space of branch nodes and
slopes, with the denominator of the plane parameter cleared. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford.Cubic Mumford.DoubleSolid
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)
private abbrev J : Finset (Fin 4) := Finset.univ.erase 0
private abbrev β (p : IncidenceIndex → ℂ) (z : ℂ) := (z-l p)*(z-r p)
private abbrev α (p : IncidenceIndex → ℂ) (z : ℂ) := (z-l p)/(r p-l p)

/-- Ring of the four independent parameters of the marked conic. -/
abbrev GaussianNodeConicBase := MvPolynomial (Fin 4) ℂ

private abbrev B := GaussianNodeConicBase
private abbrev Cc : B := MvPolynomial.X 0
private abbrev Ss : B := MvPolynomial.X 1
private abbrev Yy : B := MvPolynomial.X 2
private abbrev Uu : B := MvPolynomial.X 3
private abbrev K (z : ℂ) : B := MvPolynomial.C z

private def nodeConstant (p : IncidenceIndex → ℂ) (z : ℂ) : B :=
  K (β p z) * (K z - Yy)

/-- Denominator of the plane parameter. -/
def gaussianNodeDenominator (p : IncidenceIndex → ℂ) : B :=
  (Ss-1) * ∏ i ∈ J, nodeConstant p (p (.inr i))

/-- Numerator of the plane parameter. -/
def gaussianNodeNumerator (p : IncidenceIndex → ℂ) : B :=
  -(Cc^2 * Ss * ∏ i ∈ J, nodeConstant p (p (.inl i)))

theorem gaussianNodeDenominator_eval (p : IncidenceIndex → ℂ) (z : Fin 4 → ℂ) :
    MvPolynomial.eval z (gaussianNodeDenominator p) =
      (gaussianQuarticNodeParameterDenominator p (z 1)).eval (z 2) := by
  rw [gaussianQuarticNodeParameterDenominator_eval]
  simp only [gaussianNodeDenominator,nodeConstant,map_mul,map_sub,map_prod,map_one,
    MvPolynomial.eval_X,MvPolynomial.eval_C]

theorem gaussianNodeNumerator_eval (p : IncidenceIndex → ℂ) (z : Fin 4 → ℂ) :
    MvPolynomial.eval z (gaussianNodeNumerator p) =
      (gaussianQuarticNodeParameterNumerator p (z 0) (z 1)).eval (z 2) := by
  rw [gaussianQuarticNodeParameterNumerator_eval]
  simp only [gaussianNodeNumerator,nodeConstant,map_neg,map_mul,map_sub,map_prod,map_pow,
    MvPolynomial.eval_X,MvPolynomial.eval_C]

private def nodeBranch (p : IncidenceIndex → ℂ) (z : ℂ) : B[X] :=
  let D := gaussianNodeDenominator p
  let N := gaussianNodeNumerator p
  Polynomial.C (D * nodeConstant p z) +
    Polynomial.C (D * (1-K (β p z)*Uu) + K (α p z)*(N-D)) * Polynomial.X

abbrev gaussianNodeBranchPolynomial := nodeBranch

private def nodeResidual (p : IncidenceIndex → ℂ) : B[X] :=
  Polynomial.C (Cc^2*Ss*gaussianNodeDenominator p) *
    (∏ i ∈ J, nodeBranch p (p (.inl i))) +
  Polynomial.C ((Ss-1)*gaussianNodeNumerator p) * ∏ i ∈ J, nodeBranch p (p (.inr i))

/-- The homogenizing scale on the ordinate is the square of the
denominator of the plane parameter. -/
def gaussianNodeConicPolynomial (p : IncidenceIndex → ℂ) : B[X] :=
  Polynomial.C (Cc*Ss*(Ss-1)) * (nodeResidual p).divX

private theorem nodeBranch_degree (p : IncidenceIndex → ℂ) (z : ℂ) :
    (nodeBranch p z).natDegree ≤ 1 := by
  unfold nodeBranch
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le (by simp only [Polynomial.natDegree_C]; decide)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

private theorem nodeResidual_degree (p : IncidenceIndex → ℂ) :
    (nodeResidual p).natDegree ≤ 3 := by
  have hProd (a : Fin 4 → IncidenceIndex) : (∏ i ∈ J, nodeBranch p (p (a i))).natDegree ≤ 3 := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ i ∈ J, 1 := Finset.sum_le_sum fun i _ => nodeBranch_degree p (p (a i))
      _ = 3 := by decide
  unfold nodeResidual
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (hProd Sum.inl))
    ((Polynomial.natDegree_C_mul_le _ _).trans (hProd Sum.inr)))

theorem gaussianNodeConicPolynomial_degree (p : IncidenceIndex → ℂ) :
    (gaussianNodeConicPolynomial p).natDegree ≤ 2 := by
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  exact Nat.sub_le_sub_right (nodeResidual_degree p) 1

private theorem map_divX {A S : Type*} [CommRing A] [CommRing S]
    (φ : A →+* S) (f : A[X]) : f.divX.map φ = (f.map φ).divX := by
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_map,Polynomial.coeff_divX]

private theorem divX_C_mul {A : Type*} [CommRing A] (d : A) (f : A[X]) :
    (Polynomial.C d * f).divX = Polynomial.C d * f.divX := by
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_divX,Polynomial.coeff_C_mul]

private abbrev scalarBranch := gaussianQuarticScalarBranch

private theorem nodeBranch_map (p : IncidenceIndex → ℂ) (v : Fin 4 → ℂ) (t z : ℂ)
    (ht : MvPolynomial.eval v (gaussianNodeNumerator p) =
      t * MvPolynomial.eval v (gaussianNodeDenominator p)) :
    (nodeBranch p z).map (MvPolynomial.eval v) =
      Polynomial.C (MvPolynomial.eval v (gaussianNodeDenominator p)) *
        scalarBranch p t (v 2) (v 3) z := by
  let D := MvPolynomial.eval v (gaussianNodeDenominator p)
  have hSlope : D*(1-β p z*v 3) + α p z*(t*D-D) =
      D*(1 + α p z*(t-1) - β p z*v 3) := by ring
  have h₀ : MvPolynomial.eval v (gaussianNodeDenominator p * nodeConstant p z) =
      D * (β p z*(z-v 2)) := by
    simp only [nodeConstant,map_mul,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,D]
  have h₁ : MvPolynomial.eval v (gaussianNodeDenominator p * (1-K (β p z)*Uu) +
      K (α p z)*(gaussianNodeNumerator p-gaussianNodeDenominator p)) =
      D*(1+α p z*(t-1)-β p z*v 3) := by
    simp only [map_add,map_mul,map_sub,map_one,MvPolynomial.eval_X,MvPolynomial.eval_C,ht]
    exact hSlope
  simp only [nodeBranch,gaussianQuarticScalarBranch_eq,Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_mul,Polynomial.map_X,h₀,h₁]
  rw [mul_add]
  have hLeft : Polynomial.C D * Polynomial.C (β p z*(z-v 2)) =
      Polynomial.C (D*(β p z*(z-v 2))) := Polynomial.C_mul.symm
  have hRight : Polynomial.C D *
      (Polynomial.C (1+α p z*(t-1)-β p z*v 3) * Polynomial.X) =
      Polynomial.C (D*(1+α p z*(t-1)-β p z*v 3)) * Polynomial.X := by
    rw [← mul_assoc, ← Polynomial.C_mul]
  change _ = Polynomial.C D * Polynomial.C (β p z*(z-v 2)) + Polynomial.C D * _
  rw [hLeft,hRight]

/-- Specialization is the previously verified affine conic, up to
the square used to change its ordinate. -/
theorem gaussianNodeConicPolynomial_map (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (v : Fin 4 → ℂ) (t : ℂ)
    (ht : MvPolynomial.eval v (gaussianNodeNumerator p) =
      t * MvPolynomial.eval v (gaussianNodeDenominator p)) :
    (gaussianNodeConicPolynomial p).map (MvPolynomial.eval v) =
      Polynomial.C ((MvPolynomial.eval v (gaussianNodeDenominator p))^4) *
        gaussianQuarticSlopeRadicand p (v 0) (v 1) t (v 2) (v 3) := by
  let e := MvPolynomial.eval v
  let D := e (gaussianNodeDenominator p)
  have heC : e Cc = v 0 := MvPolynomial.eval_X _
  have heS : e Ss = v 1 := MvPolynomial.eval_X _
  have hN : e (gaussianNodeNumerator p) = t * D := ht
  have hProd (side : Fin 4 → IncidenceIndex) :
      (∏ i ∈ J, (nodeBranch p (p (side i))).map e) =
        Polynomial.C (D^3) * ∏ i ∈ J, scalarBranch p t (v 2) (v 3) (p (side i)) := by
    have H (i : Fin 4) : (nodeBranch p (p (side i))).map e =
        Polynomial.C D * scalarBranch p t (v 2) (v 3) (p (side i)) := nodeBranch_map p v t _ ht
    simp only [H]
    rw [Finset.prod_mul_distrib, Finset.prod_const, show J.card = 3 from by decide, ← map_pow]
  have hResidual : (nodeResidual p).map e =
      Polynomial.C (D^4) *
        (Polynomial.C ((v 0)^2*v 1) * (∏ i ∈ J, scalarBranch p t (v 2) (v 3) (p (.inl i))) +
          Polynomial.C ((v 1-1)*t) * ∏ i ∈ J, scalarBranch p t (v 2) (v 3) (p (.inr i))) := by
    have h₀ : e (Cc^2*Ss*gaussianNodeDenominator p) = (v 0)^2*v 1*D := by
      simp only [map_mul,map_pow,heC,heS,D]
    have h₁ : e ((Ss-1)*gaussianNodeNumerator p) = (v 1-1)*(t*D) := by
      rw [map_mul,map_sub,map_one,heS,hN]
    simp only [nodeResidual,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_C,
      hProd,h₀,h₁]
    simp only [map_mul Polynomial.C,map_pow Polynomial.C]
    ring
  have hC : e (Cc*Ss*(Ss-1)) = v 0*v 1*(v 1-1) := by
    rw [map_mul,map_mul,map_sub,map_one,heC,heS]
  change (gaussianNodeConicPolynomial p).map e = Polynomial.C (D^4) * _
  rw [gaussianNodeConicPolynomial,Polynomial.map_mul,Polynomial.map_C,hC,map_divX,hResidual,divX_C_mul,
    gaussianQuarticSlopeRadicand,gaussianQuarticConic_map_eq_branchProducts p hp]
  rw [← mul_assoc, ← mul_assoc, mul_comm (Polynomial.C (v 0*v 1*(v 1-1))) (Polynomial.C (D^4))]

private theorem nodeBranch_eval_zero (p : IncidenceIndex → ℂ) (z : ℂ) :
    (nodeBranch p z).eval 0 = gaussianNodeDenominator p * nodeConstant p z := by
  simp only [nodeBranch,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
    mul_zero, add_zero]

private theorem nodeResidual_coeff_zero (p : IncidenceIndex → ℂ) :
    (nodeResidual p).coeff 0 = 0 := by
  let D := gaussianNodeDenominator p
  let N := gaussianNodeNumerator p
  let L := ∏ i ∈ J, nodeConstant p (p (.inl i))
  let R := ∏ i ∈ J, nodeConstant p (p (.inr i))
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [nodeResidual,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,
    nodeBranch_eval_zero]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,show J.card = 3 from by decide]
  change Cc^2*Ss*D*(D^3*L) + (Ss-1)*N*(D^3*R) = 0
  change Cc^2*Ss*((Ss-1)*R)*(((Ss-1)*R)^3*L) +
    (Ss-1)*(-(Cc^2*Ss*L))*(((Ss-1)*R)^3*R) = 0
  ring

section Specialization

variable {R : Type*} [CommRing R] [Algebra ℂ R]

private abbrev K' (z : ℂ) : R := algebraMap ℂ R z

theorem gaussianNodeBranchPolynomial_eval₂ (p : IncidenceIndex → ℂ) (v : Fin 4 → R) (t x : R) (z : ℂ)
    (ht : MvPolynomial.aeval v (gaussianNodeNumerator p) =
      t * MvPolynomial.aeval v (gaussianNodeDenominator p)) :
    (gaussianNodeBranchPolynomial p z).eval₂ (MvPolynomial.aeval v).toRingHom x =
      MvPolynomial.aeval v (gaussianNodeDenominator p) *
        fixedIncidenceValue (gaussianNodeSlopeCoordinates p (v 1) t (v 2) (v 3) x) z := by
  let e : B →ₐ[ℂ] R := MvPolynomial.aeval v
  let D := e (gaussianNodeDenominator p)
  have h₀ : e (gaussianNodeDenominator p * nodeConstant p z) = D*(K' (β p z)*(K' z-v 2)) := by
    simp only [nodeConstant,map_mul,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,e,D]
  have h₁ : e (gaussianNodeDenominator p * (1-K (β p z)*Uu) +
      K (α p z)*(gaussianNodeNumerator p-gaussianNodeDenominator p)) =
      D*(1+K' (α p z)*(t-1)-K' (β p z)*v 3) := by
    change e (gaussianNodeNumerator p) = t*D at ht
    let Ψ := e (gaussianNodeDenominator p)
    calc
      _ = Ψ*(1-K' (β p z)*v 3)+K' (α p z)*(t*D-Ψ) := by
        simp only [map_add,map_mul,map_sub,map_one,ht,show e Uu = v 3 from MvPolynomial.aeval_X _ _,
          show ∀ b, e (K b) = K' b from fun b => MvPolynomial.aeval_C _ _,Ψ]
      _ = _ := by change D*(1-K' (β p z)*v 3)+K' (α p z)*(t*D-D) = _; ring
  rw [fixedIncidenceValue_gaussianNodeSlope]
  change (nodeBranch p z).eval₂ e.toRingHom x = _
  simp only [nodeBranch,Polynomial.eval₂_add,Polynomial.eval₂_C,Polynomial.eval₂_mul,
    Polynomial.eval₂_X]
  change e (gaussianNodeDenominator p * nodeConstant p z) +
    e (gaussianNodeDenominator p * (1-K (β p z)*Uu) +
      K (α p z)*(gaussianNodeNumerator p-gaussianNodeDenominator p))*x = D * _
  rw [h₀,h₁]
  ring

/-- The polynomial conic equation and the Weierstrass equation agree
after rescaling the ordinate. This identity holds over any complex algebra. -/
theorem gaussianNodeConic_reconstructs_radicand
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (v : Fin 4 → R) (t x : R)
    (ht : MvPolynomial.aeval v (gaussianNodeNumerator p) =
      t * MvPolynomial.aeval v (gaussianNodeDenominator p)) :
    x^2 * (gaussianNodeConicPolynomial p).eval₂ (MvPolynomial.aeval v).toRingHom x =
      (MvPolynomial.aeval v (gaussianNodeDenominator p))^4 *
        (v 0 * gaussianUntwistedRadicand (v 0) (v 1)
          (fixedIncidenceBlock p (gaussianNodeSlopeCoordinates p (v 1) t (v 2) (v 3) x) Sum.inl)
          (fixedIncidenceBlock p (gaussianNodeSlopeCoordinates p (v 1) t (v 2) (v 3) x) Sum.inr)) := by
  let e : B →ₐ[ℂ] R := MvPolynomial.aeval v
  let D := e (gaussianNodeDenominator p)
  let E := Polynomial.eval₂RingHom e.toRingHom x
  have hEC (b : B) : E (Polynomial.C b) = e b := Polynomial.eval₂_C _ _
  have hEX : E Polynomial.X = x := Polynomial.eval₂_X _ _
  let a := gaussianNodeSlopeCoordinates p (v 1) t (v 2) (v 3) x
  let P (b : Fin 4 → IncidenceIndex) := ∏ i ∈ J, fixedIncidenceValue a (p (b i))
  have hProd (b : Fin 4 → IncidenceIndex) :
      E (∏ i ∈ J, nodeBranch p (p (b i))) = D^3*P b := by
    have H (i : Fin 4) : E (nodeBranch p (p (b i))) = D * fixedIncidenceValue a (p (b i)) :=
      gaussianNodeBranchPolynomial_eval₂ p v t x _ ht
    rw [map_prod]
    simp only [H, Finset.prod_mul_distrib, Finset.prod_const, show J.card = 3 by decide,P]
  have hE : E (nodeResidual p) =
      D^4*((v 0)^2*v 1*P Sum.inl + (v 1-1)*t*P Sum.inr) := by
    have hVars : e Cc = v 0 ∧ e Ss = v 1 := ⟨MvPolynomial.aeval_X _ _, MvPolynomial.aeval_X _ _⟩
    have hN : e (gaussianNodeNumerator p) = t*D := ht
    have h₀ : E (Polynomial.C (Cc^2*Ss*gaussianNodeDenominator p)) = (v 0)^2*v 1*D := by
      rw [hEC,map_mul,map_mul,map_pow,hVars.1,hVars.2]
    have h₁ : E (Polynomial.C ((Ss-1)*gaussianNodeNumerator p)) = (v 1-1)*(t*D) := by
      rw [hEC,map_mul,map_sub,map_one,hVars.2,hN]
    simp only [nodeResidual,map_add E,map_mul E,h₀,h₁,hProd]
    ring
  have hDivX : E ((nodeResidual p).divX) * x = E (nodeResidual p) := by
    have h := congrArg E (Polynomial.divX_mul_X_add (nodeResidual p))
    rw [nodeResidual_coeff_zero,Polynomial.C_0,add_zero,map_mul,hEX] at h
    exact h
  have hConic : E (gaussianNodeConicPolynomial p) =
      v 0*v 1*(v 1-1) * E ((nodeResidual p).divX) := by
    rw [gaussianNodeConicPolynomial,map_mul,hEC]
    simp only [e,map_mul,map_sub,map_one,MvPolynomial.aeval_X]
  have hBlock (b : Fin 4 → IncidenceIndex) : fixedIncidenceBlock p a b =
      fixedIncidenceValue a (p (b 0)) * P b :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 4))).symm
  change x^2 * E (gaussianNodeConicPolynomial p) = D^4 *
    (v 0 * gaussianUntwistedRadicand (v 0) (v 1) (fixedIncidenceBlock p a Sum.inl)
      (fixedIncidenceBlock p a Sum.inr))
  rw [hConic,hBlock Sum.inl,hBlock Sum.inr,show fixedIncidenceValue a (p (.inl 0)) = x
      from gaussianNodeSlope_left p _ _ _ _ _,
    show fixedIncidenceValue a (p (.inr 0)) = t*x from gaussianNodeSlope_right p hp _ _ _ _ _]
  calc
    _ = v 0*v 1*(v 1-1)*x*(E ((nodeResidual p).divX)*x) := by ring
    _ = _ := by rw [hDivX,hE]; unfold gaussianUntwistedRadicand; ring

end Specialization

#print axioms gaussianNodeConicPolynomial_degree
#print axioms gaussianNodeConicPolynomial_map
#print axioms gaussianNodeConic_reconstructs_radicand

end
end MumfordUpstream.GaussianWeierstrassScheme
