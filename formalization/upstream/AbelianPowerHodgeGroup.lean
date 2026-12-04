import MumfordUpstream.AbelianPowerBasis
import MumfordUpstream.HodgeDiagonalTransport
import MumfordUpstream.HodgeClosureBaseChange

/-! # The diagonal Hodge action on the cohomology of an actual power -/

namespace Mumford.AbelianPowerHodge

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open Mumford.HodgeCircle Mumford.AbelianProducts Mumford.AbelianH1Product
open Mumford.ExteriorSquare (AbelianVariety HodgeOne)
open Mumford.PowerTensorCoordinates
open scoped MatrixGroups
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1100000

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev Power (A : AbelianVariety) (r : ℕ) := finiteProduct r (fun _ => A)

private def copies (A : AbelianVariety) (r : ℕ) (K : Type*) [Field K] [Algebra ℚ K] :
    (K ⊗[ℚ] H1 (Power A r)) ≃ₗ[K] (Fin (r + 1) → K ⊗[ℚ] H1 A) :=
  ((finiteProductH1Equiv r (fun _ => A)).baseChange ℚ K _ _).trans
    (TensorProduct.piRight ℚ K K fun _ : Fin (r + 1) => H1 A)

private theorem copies_tmul (A : AbelianVariety) (r : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    (c : K) (v : H1 (Power A r)) (i : Fin (r + 1)) :
    copies A r K (c ⊗ₜ[ℚ] v) i = c ⊗ₜ[ℚ] finiteProductH1Equiv r (fun _ => A) v i := by
  simp only [copies, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]

private theorem copies_component (A : AbelianVariety) (r : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    (v : K ⊗[ℚ] H1 (Power A r)) (i : Fin (r + 1)) :
    copies A r K v i = (componentH1 r (fun _ => A) i).baseChange K v := by
  induction v using TensorProduct.inductionOn with
  | tmul c v => rw [copies_tmul, LinearMap.baseChange_tmul]; rfl
  | add v w hv hw => rw [map_add, Pi.add_apply, hv, hw, map_add]

/-- The exact diagonal copy of a complex automorphism on the actual first
cohomology of the abelian power. -/
def powerDiagonal (A : AbelianVariety) (r : ℕ) :
    (Complexification (H1 A) ≃ₗ[ℂ] Complexification (H1 A)) →*
      (Complexification (H1 (Power A r)) ≃ₗ[ℂ] Complexification (H1 (Power A r))) where
  toFun T := ((copies A r ℂ).trans (LinearEquiv.piCongrRight fun _ => T)).trans (copies A r ℂ).symm
  map_one' := by
    ext v
    apply (copies A r ℂ).injective
    funext i
    simp [LinearEquiv.piCongrRight_apply]
  map_mul' f g := by
    ext v
    apply (copies A r ℂ).injective
    funext i
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.piCongrRight_apply,
      LinearEquiv.mul_apply]

private theorem copies_diagonal (A : AbelianVariety) (r : ℕ)
    (T : Complexification (H1 A) ≃ₗ[ℂ] Complexification (H1 A))
    (v : Complexification (H1 (Power A r))) (i : Fin (r + 1)) :
    copies A r ℂ (powerDiagonal A r T v) i = T (copies A r ℂ v i) := by
  simp [powerDiagonal]

private def uncurry {ι κ K : Type*} [Field K] : (ι → κ → K) ≃ₗ[K] (ι × κ → K) where
  toFun f jk := f jk.1 jk.2
  invFun f j k := f (j,k)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The repeated rational basis in the actual cohomology of the power. -/
def powerRationalH1Basis {ι : Type*} [Fintype ι] (A : AbelianVariety) (r : ℕ) (b₀ : Basis ι ℚ (H1 A)) :
    Basis (Fin (r + 1) × ι) ℚ (H1 (Power A r)) :=
  Basis.ofEquivFun ((finiteProductH1Equiv r (fun _ => A)).trans
    ((LinearEquiv.piCongrRight fun _ : Fin (r + 1) => b₀.equivFun).trans uncurry))

private theorem powerRationalH1Basis_repr {ι : Type*} [Fintype ι] (A : AbelianVariety) (r : ℕ)
    (b₀ : Basis ι ℚ (H1 A)) (v : H1 (Power A r)) (i : Fin (r + 1)) (j : ι) :
    (powerRationalH1Basis A r b₀).repr v (i,j) = b₀.repr (finiteProductH1Equiv r (fun _ => A) v i) j := by
  change (powerRationalH1Basis A r b₀).equivFun v (i,j) = b₀.equivFun _ j
  rw [powerRationalH1Basis, Basis.equivFun_ofEquivFun]
  rfl

private theorem powerRationalH1Basis_baseChange_repr {ι : Type*} [Fintype ι]
    (A : AbelianVariety) (r : ℕ) (b₀ : Basis ι ℚ (H1 A)) (K : Type*) [Field K] [Algebra ℚ K]
    (v : K ⊗[ℚ] H1 (Power A r)) (i : Fin (r + 1)) (j : ι) :
    ((powerRationalH1Basis A r b₀).baseChange K).repr v (i,j) =
      (b₀.baseChange K).repr (copies A r K v i) j := by
  induction v using TensorProduct.inductionOn with
  | tmul c v => rw [copies_tmul, Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul, powerRationalH1Basis_repr]
  | add v w hv hw => simp [hv, hw]

private theorem copies_basis {ι : Type*} [Fintype ι] (A : AbelianVariety) (r : ℕ) (b₀ : Basis ι ℚ (H1 A))
    (i j : Fin (r + 1)) (k : ι) :
    copies A r ℂ (((powerRationalH1Basis A r b₀).baseChange ℂ) (j,k)) i =
      if i = j then (b₀.baseChange ℂ) k else 0 := by
  classical
  apply (b₀.baseChange ℂ).repr.injective
  ext l
  rw [← powerRationalH1Basis_baseChange_repr, Basis.repr_self]
  by_cases h : i = j
  · subst i
    simp [Finsupp.single_apply]
  · simp [h]

private theorem powerDiagonal_matrix {ι : Type*} [Fintype ι] (A : AbelianVariety) (r : ℕ)
    (b₀ : Basis ι ℚ (H1 A)) (T : Complexification (H1 A) ≃ₗ[ℂ] Complexification (H1 A))
    (i j : Fin (r + 1) × ι) :
    endomorphismMatrix ((powerRationalH1Basis A r b₀).baseChange ℂ) (powerDiagonal A r T).toLinearMap i j =
      if i.1 = j.1 then endomorphismMatrix (b₀.baseChange ℂ) T.toLinearMap i.2 j.2 else 0 := by
  unfold endomorphismMatrix
  rw [powerRationalH1Basis_baseChange_repr]
  change (b₀.baseChange ℂ).repr (copies A r ℂ (powerDiagonal A r T _) i.1) i.2 = _
  rw [copies_diagonal, copies_basis]
  split <;> simp

private theorem powerDiagonal_circle (A : AbelianVariety) (r : ℕ) (H : HodgeOne A) (J : HodgeOne (Power A r))
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (Power A r).h1Holomorphic) (j₂ : J.antiholomorphic = (Power A r).h1Antiholomorphic)
    (z : ℂˣ) : powerDiagonal A r (weightOneEquiv H z) = weightOneEquiv J z := by
  ext v
  apply (copies A r ℂ).injective
  funext i
  rw [copies_diagonal]
  have hsup : v ∈ J.holomorphic ⊔ J.antiholomorphic := by
    rw [J.complementary.sup_eq_top]
    trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hsup
  have hu' : copies A r ℂ u i ∈ H.holomorphic := by
    rw [h₁, copies_component]
    exact (finiteProductH1Equiv_hodge_types r (fun _ => A) u).1.mp (j₁ ▸ hu) i
  have hw' : copies A r ℂ w i ∈ H.antiholomorphic := by
    rw [h₂, copies_component]
    exact (finiteProductH1Equiv_hodge_types r (fun _ => A) w).2.mp (j₂ ▸ hw) i
  change weightOneAction H z (copies A r ℂ (u + w) i) =
    copies A r ℂ (weightOneAction J z (u + w)) i
  rw [map_add, Pi.add_apply, map_add, map_add, map_add, Pi.add_apply]
  rw [weightOneAction_of_type H z true _ hu', weightOneAction_of_type H z false _ hw',
    weightOneAction_of_type J z true _ hu, weightOneAction_of_type J z false _ hw, map_smul, map_smul]
  rfl

/-- Membership in the actual rational Hodge group passes from one
abelian variety to the diagonal action on any of its positive powers. -/
theorem powerDiagonal_mem_hodge_group {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : AbelianVariety) (r : ℕ) (H : HodgeOne A) (J : HodgeOne (Power A r))
    [LinearOrder (Fin (r + 1) × ι)]
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (Power A r).h1Holomorphic) (j₂ : J.antiholomorphic = (Power A r).h1Antiholomorphic)
    (b₀ : Basis ι ℚ (H1 A)) (T : Complexification (H1 A) ≃ₗ[ℂ] Complexification (H1 A))
    (hT : T ∈ rationalAlgebraicHodgeGroup H b₀) :
    powerDiagonal A r T ∈ rationalAlgebraicHodgeGroup J (powerRationalH1Basis A r b₀) :=
  diagonalHom_mem_hodge_group H J b₀ (powerRationalH1Basis A r b₀) (powerDiagonal A r)
    (powerDiagonal_matrix A r b₀) (powerDiagonal_circle A r H J h₁ h₂ j₁ j₂) hT

#print axioms powerDiagonal_mem_hodge_group

/-- Index a single eight-dimensional split tensor module as one copy. -/
def singleWordBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (b : Basis FactorWord K V) :
    Basis (PUnit.{1} × FactorWord) K V := b.reindex (Equiv.punitProd FactorWord).symm

@[simp] theorem singleWordBasis_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis FactorWord K V) (j : PUnit.{1} × FactorWord) : singleWordBasis b j = b j.2 := by
  simp [singleWordBasis]

private theorem powerH1Basis_repr_copies {K α : Type*} [Field K] [Algebra ℚ K] [Fintype α]
    (A : AbelianVariety) (r : ℕ) (b : Basis α K (K ⊗[ℚ] H1 A))
    (v : K ⊗[ℚ] H1 (Power A r)) (i : Fin (r + 1)) (j : α) :
    (powerH1Basis A r b).repr v (i,j) = b.repr (copies A r K v i) j := by
  change (powerH1Basis A r b).equivFun v (i,j) = b.equivFun (copies A r K v i) j
  rw [powerH1Basis, Basis.equivFun_ofEquivFun]
  rfl

private theorem copies_factorwise {K : Type*} [Field K] [Algebra ℚ K]
    (A : AbelianVariety) (r : ℕ) (b : Basis FactorWord K (K ⊗[ℚ] H1 A))
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (v : K ⊗[ℚ] H1 (Power A r)) (i : Fin (r + 1)) :
    copies A r K (factorwiseAction (powerH1Basis A r b) M v) i =
      factorwiseAction (singleWordBasis b) M (copies A r K v i) := by
  apply (singleWordBasis b).repr.injective
  ext ⟨_, w⟩
  rw [factorwiseAction_repr]
  simp only [singleWordBasis, Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.punitProd_apply]
  rw [← powerH1Basis_repr_copies, factorwiseAction_repr]
  simp only [powerH1Basis_repr_copies]

private theorem extendCopies {K : Type*} [Field K] [Algebra ℚ K] (e : K →ₐ[ℚ] ℂ)
    (A : AbelianVariety) (r : ℕ) (x : K ⊗[ℚ] H1 (Power A r)) (i : Fin (r + 1)) :
    copies A r ℂ (extendCoefficients e (H1 (Power A r)) x) i =
      extendCoefficients e (H1 A) (copies A r K x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => simp only [extendCoefficients_tmul, copies_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem singleCopy_factorAction {K : Type*} [Field K] [Algebra ℚ K]
    (A : AbelianVariety) (b : Basis FactorWord K (K ⊗[ℚ] H1 A))
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (v : K ⊗[ℚ] H1 A) :
    factorwiseAction (singleWordBasis b) M v = Mumford.ExteriorSquare.factorAction b M v := by
  apply (singleWordBasis b).repr.injective
  ext ⟨i, w⟩
  rw [factorwiseAction_repr]
  simp only [singleWordBasis, Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.punitProd_apply]
  rw [Mumford.ExteriorSquare.factorAction_repr]
  rfl

/-- The split action on the actual square commutes with pullback from
either factor. -/
theorem factorwise_squareProjection {K : Type*} [Field K] [Algebra ℚ K]
    (A : AbelianVariety) (b : Basis FactorWord K (K ⊗[ℚ] H1 A))
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (j : Fin 2) (v : K ⊗[ℚ] H1 A) :
    let f := (CMAbelianVariety.CM.AbelianVariety.h1Pullback (factorProjection 1 (fun _ => A) j)).baseChange K
    factorwiseAction (powerH1Basis A 1 b) M (f v) = f (Mumford.ExteriorSquare.factorAction b M v) := by
  let f := (CMAbelianVariety.CM.AbelianVariety.h1Pullback (factorProjection 1 (fun _ => A) j)).baseChange K
  change factorwiseAction (powerH1Basis A 1 b) M (f v) = f _
  apply (copies A 1 K).injective
  funext i
  have h (w : K ⊗[ℚ] H1 A) : copies A 1 K (f w) i = if i = j then w else 0 := by
    rw [copies_component]
    change ((componentH1 1 (fun _ => A) i).baseChange K).comp f w = _
    simp only [f, ← LinearMap.baseChange_comp, componentH1_square_projection]
    split <;> simp [LinearMap.baseChange_id]
  rw [copies_factorwise, h, h, singleCopy_factorAction]
  split <;> simp

/-- A comparison for the scalar-extended first cohomology of one factor
intertwines the induced diagonal actions on its actual power. -/
theorem powerDiagonal_extend_intertwining {K : Type*} [Field K] [Algebra ℚ K] (e : K →ₐ[ℚ] ℂ)
    (A : AbelianVariety) (r : ℕ) (b : Basis FactorWord K (K ⊗[ℚ] H1 A))
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (S : (ℂ ⊗[ℚ] H1 A) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H1 A))
    (hS : ∀ x, extendCoefficients e (H1 A) (Mumford.ExteriorSquare.factorAction b M x) =
      S (extendCoefficients e (H1 A) x)) (v : K ⊗[ℚ] H1 (Power A r)) :
    extendCoefficients e (H1 (Power A r)) (factorwiseAction (powerH1Basis A r b) M v) =
      powerDiagonal A r S (extendCoefficients e (H1 (Power A r)) v) := by
  apply (copies A r ℂ).injective
  funext i
  rw [extendCopies, copies_factorwise, copies_diagonal, extendCopies, singleCopy_factorAction]
  exact hS _

private theorem extend_repr {K W α : Type*} [Field K] [Algebra ℚ K] [AddCommGroup W] [Module ℚ W] [Fintype α]
    (e : K →ₐ[ℚ] ℂ) (b : Basis α K (K ⊗[ℚ] W)) (d : Basis α ℂ (ℂ ⊗[ℚ] W))
    (h : ∀ j, extendCoefficients e W (b j) = d j) (v : K ⊗[ℚ] W) (j : α) :
    d.repr (extendCoefficients e W v) j = e (b.repr v j) := by
  classical
  have hs : extendCoefficients e W v = ∑ k, e (b.repr v k) • d k := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smulₛₗ, h]
    rfl
  rw [hs]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [Finsupp.single_eq_of_ne (Ne.symm hk), mul_zero]
  · simp

private theorem extendFactorwise {K W α : Type*} [Field K] [Algebra ℚ K] [AddCommGroup W] [Module ℚ W]
    [Fintype α] [DecidableEq α] (e : K →ₐ[ℚ] ℂ)
    (b : Basis (α × FactorWord) K (K ⊗[ℚ] W)) (d : Basis (α × FactorWord) ℂ (ℂ ⊗[ℚ] W))
    (h : ∀ j, extendCoefficients e W (b j) = d j) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (v : K ⊗[ℚ] W) :
    extendCoefficients e W (factorwiseAction b M v) =
      factorwiseAction d (fun j => e.toRingHom.mapMatrix (M j)) (extendCoefficients e W v) := by
  apply d.repr.injective
  ext ⟨i,w⟩
  rw [extend_repr e b d h, factorwiseAction_repr, factorwiseAction_repr, map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_mul, extend_repr e b d h]
  change e (∏ j, M j (w j) (y j)) * e (b.repr v (i,y)) =
    (∏ j, e (M j (w j) (y j))) * e (b.repr v (i,y))
  rw [map_prod]

/-- The split action on one copy is compatible with the given embedding of
its coefficient field into the complex numbers. -/
theorem extend_factorAction {K : Type*} [Field K] [Algebra ℚ K] (e : K →ₐ[ℚ] ℂ)
    (A : AbelianVariety) (b : Basis FactorWord K (K ⊗[ℚ] H1 A))
    (d : Basis FactorWord ℂ (ℂ ⊗[ℚ] H1 A))
    (h : ∀ j, extendCoefficients e (H1 A) (b j) = d j)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (g : Fin 3 → SL(2, ℂ))
    (hg : ∀ i, (g i).val = e.toRingHom.mapMatrix (M i)) (v : K ⊗[ℚ] H1 A) :
    extendCoefficients e (H1 A) (Mumford.ExteriorSquare.factorAction b M v) =
      tensorStandardRepresentation (singleWordBasis d) g (extendCoefficients e (H1 A) v) := by
  rw [← singleCopy_factorAction]
  have h' (j : PUnit.{1} × FactorWord) :
      extendCoefficients e (H1 A) (singleWordBasis b j) = singleWordBasis d j := by
    simpa using h j.2
  rw [extendFactorwise e (singleWordBasis b) (singleWordBasis d) h' M]
  change factorwiseAction (singleWordBasis d) _ _ = factorwiseAction (singleWordBasis d) (fun i => (g i).val) _
  rw [funext hg]

/-- The split action over an embedded coefficient field on the actual power
is the coefficient restriction of the diagonal complex split action. -/
theorem powerDiagonal_extend_split_action {K : Type*} [Field K] [Algebra ℚ K] (e : K →ₐ[ℚ] ℂ)
    (A : AbelianVariety) (r : ℕ) (b : Basis FactorWord K (K ⊗[ℚ] H1 A))
    (d : Basis FactorWord ℂ (ℂ ⊗[ℚ] H1 A)) (h : ∀ j, extendCoefficients e (H1 A) (b j) = d j)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (g : Fin 3 → SL(2, ℂ))
    (hg : ∀ i, (g i).val = e.toRingHom.mapMatrix (M i)) (v : K ⊗[ℚ] H1 (Power A r)) :
    extendCoefficients e (H1 (Power A r)) (factorwiseAction (powerH1Basis A r b) M v) =
      powerDiagonal A r (tensorStandardRepresentation (singleWordBasis d) g)
        (extendCoefficients e (H1 (Power A r)) v) := by
  apply (copies A r ℂ).injective
  funext i
  rw [extendCopies, copies_factorwise, copies_diagonal, extendCopies, singleCopy_factorAction]
  exact extend_factorAction e A b d h M g hg _

#print axioms powerDiagonal_extend_split_action

end

end Mumford.AbelianPowerHodge
