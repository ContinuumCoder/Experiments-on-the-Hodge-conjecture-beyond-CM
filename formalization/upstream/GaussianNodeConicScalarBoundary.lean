import MumfordUpstream.GaussianNodeConicChart

/-! The affine conic open meets general radial lines for general slopes
and planes of the original quartic pencil. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford Mumford.Cubic Mumford.DoubleSolid Mumford.QuadraticCover Set
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)
private abbrev A := MvPolynomial (Option (Fin 4)) ℂ
private abbrev B := GaussianNodeConicBase
private abbrev j : B →ₐ[ℂ] A := MvPolynomial.rename some

def gaussianNodeConicScalarEval (v : Fin 4 → ℂ) (x : ℂ) : A →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun i => i.elim x v)

private theorem scalarSlopeRestriction_eval (y u x : ℂ) (F : MonicPlaneCoordinates) :
    (affineSlopeLineRestriction y u F).eval x = MvPolynomial.eval ![y+u*x,x] F := by
  let E : ℂ[X] →ₐ[ℂ] ℂ := Polynomial.aeval x
  have h : E.comp (affineSlopeLineRestriction y u) = MvPolynomial.aeval ![y+u*x,x] := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,affineSlopeLineRestriction,MvPolynomial.aeval_X]
    fin_cases i
    · change E (Polynomial.C y + Polynomial.C u * Polynomial.X) = y+u*x
      simp [E]
    · exact Polynomial.aeval_X _
  exact DFunLike.congr_fun h F

private theorem scalarEval_base (v : Fin 4 → ℂ) (x : ℂ) (b : B) :
    gaussianNodeConicScalarEval v x (j b) = MvPolynomial.eval v b := by
  change ((gaussianNodeConicScalarEval v x).comp j) b = MvPolynomial.aeval v b
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,MvPolynomial.rename_X,gaussianNodeConicScalarEval,MvPolynomial.aeval_X]
  rfl

private theorem scalarEval_radial (v : Fin 4 → ℂ) (x : ℂ) :
    gaussianNodeConicScalarEval v x (MvPolynomial.X none) = x := MvPolynomial.aeval_X _ _

private theorem scalarEval_branch (p : IncidenceIndex → ℂ) (v : Fin 4 → ℂ) (x t : ℂ)
    (ht : MvPolynomial.eval v (gaussianNodeNumerator p) = t * MvPolynomial.eval v (gaussianNodeDenominator p))
    (z : ℂ) :
    gaussianNodeConicScalarEval v x (gaussianNodeConicBranchDenominator p z) =
      MvPolynomial.eval v (gaussianNodeDenominator p) *
        fixedIncidenceValue (gaussianNodeSlopeCoordinates p (v 1) t (v 2) (v 3) x) z := by
  rw [gaussianNodeConicBranchDenominator,gaussianNode_eval₂_rename_some,scalarEval_radial]
  have hv : (fun i => (gaussianNodeConicScalarEval v x) (MvPolynomial.X (some i))) = v := by
    funext i
    simp [gaussianNodeConicScalarEval]
  rw [hv]
  change (gaussianNodeBranchPolynomial p z).eval₂ (MvPolynomial.aeval v).toRingHom x = _
  exact gaussianNodeBranchPolynomial_eval₂ p v t x z ht

private theorem scalarDiscriminant_eq (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (v : Fin 4 → ℂ) (t : ℂ)
    (ht : MvPolynomial.eval v (gaussianNodeNumerator p) = t * MvPolynomial.eval v (gaussianNodeDenominator p)) :
    MvPolynomial.eval v (gaussianNodeConicDiscriminant p) =
      (MvPolynomial.eval v (gaussianNodeDenominator p))^8 *
        quadraticCoefficientDiscriminant (gaussianQuarticSlopeRadicand p (v 0) (v 1) t (v 2) (v 3)) := by
  let e := MvPolynomial.eval v
  let D := e (gaussianNodeDenominator p)
  have hScale (d : ℂ) (q : ℂ[X]) : quadraticCoefficientDiscriminant (Polynomial.C d * q) =
      d^2 * quadraticCoefficientDiscriminant q := by
    simp only [quadraticCoefficientDiscriminant,Polynomial.coeff_C_mul]
    ring
  have hMap : e (gaussianNodeConicDiscriminant p) =
      quadraticCoefficientDiscriminant ((gaussianNodeConicPolynomial p).map e) := by
    simp only [gaussianNodeConicDiscriminant,quadraticCoefficientDiscriminant,Polynomial.coeff_map,
      map_pow,map_sub,map_mul,map_ofNat]
  change e (gaussianNodeConicDiscriminant p) = D^8 * _
  rw [hMap,gaussianNodeConicPolynomial_map p hp v t ht,hScale]
  change (D^4)^2 * _ = D^8 * _
  rw [← pow_mul]

/-- The marked denominator on the radial line really is the product
of the original eight branch values and the two elliptic factors. -/
theorem gaussianNodeSlope_denominator_eq (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (s t y u x : ℂ) :
    (gaussianQuarticSlopeDenominator p s t y u).eval x =
      fixedIncidenceBlock p (gaussianNodeSlopeCoordinates p s t y u x) Sum.inl *
        fixedIncidenceBlock p (gaussianNodeSlopeCoordinates p s t y u x) Sum.inr *
          (s*(s-1)) := by
  let φ := monicPlaneRestriction (l p) (r p) t
  let E := MvPolynomial.eval ![l p+r p+y+u*x,x]
  let a := gaussianNodeSlopeCoordinates p s t y u x
  have hr : r p ≠ l p := hp.ne (by decide)
  have hZ (z : ℂ) : E (φ (monicIncidencePolynomial z)) = fixedIncidenceValue a z := by
    rw [fixedIncidenceValue_gaussianNodeSlope,show φ = monicPlaneRestriction (l p) (r p) t from rfl,
      monicPlaneRestriction_affine_branchForm _ _ _ _ hr]
    simp only [E,map_mul,map_add,map_sub,map_one,MvPolynomial.eval_C,MvPolynomial.eval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one,Algebra.algebraMap_self,RingHom.id_apply,div_eq_mul_inv]
    change _ = (z-l p)*(z-r p)*(z-y) +
      (1 + (z-l p)*(r p-l p)⁻¹*(t-1) - (z-l p)*(z-r p)*u)*x
    ring
  rw [gaussianQuarticSlopeDenominator,scalarSlopeRestriction_eval]
  change E (φ (gaussianFixedQuarticDenominator p s)) = _
  rw [gaussianFixedQuarticDenominator_eq]
  have hC (z : ℂ) : φ (MvPolynomial.C z) = MvPolynomial.C z := φ.commutes z
  simp only [fixedIncidenceBlock,monicIncidenceProduct,map_mul φ,map_sub φ,map_one φ,map_prod φ,
    hC,map_mul E,map_sub E,map_one E,map_prod E,hZ,E,MvPolynomial.eval_C]
  rfl

private theorem scalarBoundary_ne_zero (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (v : Fin 4 → ℂ) (t x : ℂ)
    (ht : MvPolynomial.eval v (gaussianNodeNumerator p) = t * MvPolynomial.eval v (gaussianNodeDenominator p))
    (hc : v 0 ≠ 0) (hs : v 1 ≠ 0) (hs₁ : v 1 ≠ 1)
    (hD : MvPolynomial.eval v (gaussianNodeDenominator p) ≠ 0)
    (hΔ : quadraticCoefficientDiscriminant (gaussianQuarticSlopeRadicand p (v 0) (v 1) t (v 2) (v 3)) ≠ 0)
    (hB : (gaussianQuarticSlopeDenominator p (v 1) t (v 2) (v 3)).eval x ≠ 0) :
    gaussianNodeConicScalarEval v x (gaussianNodeConicBoundary p) ≠ 0 := by
  let a := gaussianNodeSlopeCoordinates p (v 1) t (v 2) (v 3) x
  let E := gaussianNodeConicScalarEval v x
  have hBlock (side : Fin 4 → IncidenceIndex) (hs : fixedIncidenceBlock p a side ≠ 0)
      (i : Fin 4) : fixedIncidenceValue a (p (side i)) ≠ 0 := Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)
  rw [gaussianNodeSlope_denominator_eq p hp] at hB
  have hL : fixedIncidenceBlock p a Sum.inl ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hB).1).1
  have hR : fixedIncidenceBlock p a Sum.inr ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hB).1).2
  have hEach (i : IncidenceIndex) : fixedIncidenceValue a (p i) ≠ 0 := by
    cases i with
    | inl i => exact hBlock Sum.inl hL i
    | inr i => exact hBlock Sum.inr hR i
  change E (gaussianNodeConicBoundary p) ≠ 0
  simp only [gaussianNodeConicBoundary,map_mul,map_sub,map_one,map_prod,
    show ∀ b, E (j b) = MvPolynomial.eval v b from scalarEval_base v x,MvPolynomial.eval_X]
  refine mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hD hc) (mul_ne_zero hs (sub_ne_zero.mpr hs₁))) ?_) ?_
  · rw [scalarDiscriminant_eq p hp v t ht]
    exact mul_ne_zero (pow_ne_zero 8 hD) hΔ
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      (scalarEval_branch p v x t ht (p i)).symm ▸ mul_ne_zero hD (hEach i))

/-- General plane, slope and radial parameters supply genuine points
of the marked conic, with no additional choices on the base. -/
theorem gaussianNodeConicCofinite_scalarBoundary
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) {c s : ℂ}
    (hc : c ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    ∃ badT : Set ℂ, badT.Finite ∧ ∀ t ∉ badT, ∃ y : ℂ,
      gaussianQuarticNodeParameter p c s y = t ∧
      (gaussianQuarticNodeParameterDenominator p s).eval y ≠ 0 ∧
      ∃ badU : Set ℂ, badU.Finite ∧ ∀ u ∉ badU, ∃ badX : Set ℂ, badX.Finite ∧ ∀ x ∉ badX,
        gaussianNodeConicScalarEval ![c,s,y,u] x (gaussianNodeConicBoundary p) ≠ 0 := by
  obtain ⟨badT,hbadT,hT⟩ := gaussianQuarticConic_cofinite_rationalNode p hp hc hs hs₁
  refine ⟨badT,hbadT,fun t ht => ?_⟩
  obtain ⟨ht₀,y,hD,hY,hΔ⟩ := hT t ht
  let q := gaussianQuarticConicPolynomial p c s t y
  let Δ := quadraticCoefficientDiscriminant q
  obtain ⟨badU,hbadU,hU⟩ := gaussianQuarticSlopeDenominator_cofinite_nonzero p hp hs hs₁ ht₀ y
  refine ⟨y,hY,hD,badU ∪ Δ.rootSet ℂ,hbadU.union (Polynomial.rootSet_finite (p := Δ) ℂ),fun u hu => ?_⟩
  let g := gaussianQuarticSlopeDenominator p s t y u
  have hg : g ≠ 0 := by
    intro hz
    have h := hU u (fun hm => hu (Or.inl hm))
    apply h
    change g.eval 1 = 0
    rw [hz,Polynomial.eval_zero]
  let v : Fin 4 → ℂ := ![c,s,y,u]
  have hParam : MvPolynomial.eval v (gaussianNodeNumerator p) =
      t * MvPolynomial.eval v (gaussianNodeDenominator p) := by
    rw [gaussianNodeNumerator_eval,gaussianNodeDenominator_eval]
    exact (div_eq_iff hD).mp hY
  have hDiscr : quadraticCoefficientDiscriminant (gaussianQuarticSlopeRadicand p c s t y u) ≠ 0 := by
    have hScale (B : ℂ) :
        quadraticCoefficientDiscriminant (Polynomial.C B * q.map (Polynomial.evalRingHom u)) =
          B^2 * Δ.eval u := by
      change _ = B^2 * Polynomial.evalRingHom u Δ
      simp only [Δ,quadraticCoefficientDiscriminant,Polynomial.coeff_C_mul,Polynomial.coeff_map,
        map_sub,map_mul,map_pow,map_ofNat]
      ring
    change quadraticCoefficientDiscriminant (Polynomial.C (c*s*(s-1))*q.map _) ≠ 0
    rw [hScale]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hc hs) (sub_ne_zero.mpr hs₁)))
      (fun he => hu (Or.inr (Polynomial.mem_rootSet.mpr ⟨hΔ,he⟩)))
  refine ⟨g.rootSet ℂ,Polynomial.rootSet_finite (p := g) ℂ,fun x hx => ?_⟩
  exact scalarBoundary_ne_zero p hp v t x hParam hc hs hs₁
    (by rw [gaussianNodeDenominator_eval]; exact hD) hDiscr
    (fun he => hx (Polynomial.mem_rootSet.mpr ⟨hg,he⟩))

/-- A marked scalar point in the rational base lifts to a character
of the double cover. -/
theorem exists_gaussianNodeConic_character (p : IncidenceIndex → ℂ) (v : Fin 4 → ℂ) (x : ℂ)
    (h : gaussianNodeConicScalarEval v x (gaussianNodeConicBoundary p) ≠ 0) :
    ∃ χ : GaussianNodeConicRing p →ₐ[ℂ] ℂ, ∀ a : A,
      χ (algebraMap A (GaussianNodeConicRing p) a) = gaussianNodeConicScalarEval v x a := by
  let e := gaussianNodeConicScalarEval v x
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (e (gaussianNodeConicRadicand p)) (by decide : 0 < 2)
  let hm : IsUnit (e (gaussianNodeConicBoundary p)) := isUnit_iff_ne_zero.mpr h
  exact ⟨localizedRootLift (gaussianNodeConicRadicand p) (gaussianNodeConicBoundary p) e w hw hm,
    localizedRootLift_base _ _ e w hw hm⟩

#print axioms gaussianNodeConicCofinite_scalarBoundary

end
end MumfordUpstream.GaussianWeierstrassScheme
