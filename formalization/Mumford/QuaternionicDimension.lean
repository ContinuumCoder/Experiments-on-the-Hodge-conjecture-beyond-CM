import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Tactic

/-! # Even complex dimension of a quaternionic multiplicity space

At a compact real label, a conjugate-linear map squaring to `-1` on a
multiplicity space forces its complex dimension to be even. Taking
determinants of the square gives a nonnegative real number on the left.
-/

namespace Mumford.QuaternionicDimension

open Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem even_card_of_quaternionic_matrix (M : Matrix ι ι ℂ)
    (h : M * M.map (starRingEnd ℂ) = -1) : Even (Fintype.card ι) := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have e := congrArg Matrix.det h
  change (M * (starRingEnd ℂ).mapMatrix M).det = (-1 : Matrix ι ι ℂ).det at e
  rw [Matrix.det_mul, ← (starRingEnd ℂ).map_det, Matrix.det_neg, Matrix.det_one,
    mul_one, ho.neg_one_pow] at e
  change M.det * (starRingEnd ℂ) M.det = -1 at e
  rw [Complex.mul_conj', ← Complex.ofReal_pow] at e
  have er := congrArg Complex.re e
  change ‖M.det‖ ^ 2 = (-1 : ℝ) at er
  nlinarith [sq_nonneg ‖M.det‖]

omit [DecidableEq ι] in
private theorem mulVec_map_conjugate (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    (M.map (starRingEnd ℂ)).mulVec (fun i => star (x i)) = fun i => star (M.mulVec x i) := by
  funext i
  change (∑ j, (starRingEnd ℂ) (M i j) * (starRingEnd ℂ) (x j)) =
    (starRingEnd ℂ) (∑ j, M i j * x j)
  rw [map_sum]
  simp only [map_mul]

/-- A complex vector space carrying an actual conjugate-linear square root
of minus the identity has even dimension. -/
theorem even_card_of_quaternionic_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ v, J (J v) = -v) :
    Even (Fintype.card ι) := by
  let e := b.equivFun
  let F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun x => e (J (e.symm (fun i => star (x i))))
      map_add' := by
        intro x y
        have hc : (fun i => star ((x + y) i)) =
            (fun i => star (x i)) + (fun i => star (y i)) := by
          funext i
          exact map_add (starRingEnd ℂ) (x i) (y i)
        rw [hc, map_add, map_add, map_add]
      map_smul' := by
        intro a x
        change e (J (e.symm (fun i => star (a * x i)))) = a • e (J (e.symm fun i => star (x i)))
        have he : (fun i => star (a * x i)) = star a • fun i => star (x i) := by
          ext i
          simp [star_mul, mul_comm]
        rw [he, map_smul, map_smulₛₗ, map_smul]
        simp }
  let M := LinearMap.toMatrix' F
  have hM (x : ι → ℂ) : M.mulVec (fun i => star (x i)) = e (J (e.symm x)) := by
    rw [LinearMap.toMatrix'_mulVec]
    change e (J (e.symm (fun i => star (star (x i))))) = _
    simp
  apply even_card_of_quaternionic_matrix M
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hc := mulVec_map_conjugate M (fun i => star (x i))
  simp only [star_star, hM] at hc
  rw [hc, hM, LinearEquiv.symm_apply_apply, hJ, map_neg, LinearEquiv.apply_symm_apply]

section Multiplicity

variable {G S V : Type*} [Monoid G] [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G S} {σ : Representation ℂ G V}

private def conjugateIntertwiner (J : S →ₛₗ[starRingEnd ℂ] S) (C : V →ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ g s, J (ρ g s) = ρ g (J s)) (hC : ∀ g v, C (σ g v) = σ g (C v))
    (f : Representation.IntertwiningMap ρ σ) : Representation.IntertwiningMap ρ σ where
  toLinearMap :=
    { toFun := fun s => C (f (J s))
      map_add' := by simp
      map_smul' := by
        intro a s
        rw [map_smulₛₗ, map_smul, map_smulₛₗ]
        simp }
  isIntertwining' g := by
    ext s
    change C (f (J (ρ g s))) = σ g (C (f (J s)))
    rw [hJ, f.isIntertwining, hC]

private def multiplicityConjugation (J : S →ₛₗ[starRingEnd ℂ] S) (C : V →ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ g s, J (ρ g s) = ρ g (J s)) (hC : ∀ g v, C (σ g v) = σ g (C v)) :
    Representation.IntertwiningMap ρ σ →ₛₗ[starRingEnd ℂ] Representation.IntertwiningMap ρ σ where
  toFun := conjugateIntertwiner J C hJ hC
  map_add' f g := by
    apply DFunLike.ext
    intro s
    change C ((f + g) (J s)) = C (f (J s)) + C (g (J s))
    simp
  map_smul' a f := by
    apply DFunLike.ext
    intro s
    change C ((a • f) (J s)) = (starRingEnd ℂ) a • C (f (J s))
    rw [Representation.IntertwiningMap.coe_smul, Pi.smul_apply, map_smulₛₗ]

/-- In a representation with real structure, the multiplicity of a standard
representation carrying a quaternionic structure is even. The multiplicity
space is the actual space of equivariant linear maps from the standard. -/
theorem even_finrank_intertwiningMap_of_quaternionic_real_structure
    [FiniteDimensional ℂ (Representation.IntertwiningMap ρ σ)]
    (J : S →ₛₗ[starRingEnd ℂ] S) (C : V →ₛₗ[starRingEnd ℂ] V)
    (hJ : ∀ g s, J (ρ g s) = ρ g (J s)) (hC : ∀ g v, C (σ g v) = σ g (C v))
    (hJ₂ : ∀ s, J (J s) = -s) (hC₂ : ∀ v, C (C v) = v) :
    Even (Module.finrank ℂ (Representation.IntertwiningMap ρ σ)) := by
  simpa using even_card_of_quaternionic_map (Module.finBasis ℂ (Representation.IntertwiningMap ρ σ))
    (multiplicityConjugation J C hJ hC) (fun f => by
      apply DFunLike.ext
      intro s
      change C (C (f (J (J s)))) = -(f s)
      rw [hC₂, hJ₂, map_neg])

end Multiplicity

abbrev CompactGroup := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The standard representation of the compact group `SU(2)`. -/
def compactStandard : Representation ℂ CompactGroup (Fin 2 → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype

def compactQuaternionicStructure : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ) where
  toFun v := ![-star (v 1), star (v 0)]
  map_add' v w := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, star_add]
    ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, star_mul, mul_comm]

theorem compactQuaternionicStructure_square (v : Fin 2 → ℂ) :
    compactQuaternionicStructure (compactQuaternionicStructure v) = -v := by
  ext i
  fin_cases i <;> simp [compactQuaternionicStructure]

theorem compactQuaternionicStructure_equivariant (M : CompactGroup) (v : Fin 2 → ℂ) :
    compactQuaternionicStructure (compactStandard M v) = compactStandard M (compactQuaternionicStructure v) := by
  let A := M.val
  have hu : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp M.property.1
  have hd : A.det = 1 := M.property.2
  have hm : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
  have hstar : star A = A.adjugate := by
    calc
      star A = star A * 1 := (mul_one _).symm
      _ = (star A * A) * A.adjugate := by rw [mul_assoc, hm]
      _ = A.adjugate := by rw [hu, one_mul]
  rw [Matrix.adjugate_fin_two] at hstar
  have h00 : (starRingEnd ℂ) (A 0 0) = A 1 1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hstar
  have h01 : (starRingEnd ℂ) (A 0 1) = -A 1 0 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 0) hstar
  have h10 : (starRingEnd ℂ) (A 1 0) = -A 0 1 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hstar
  have h11 : (starRingEnd ℂ) (A 1 1) = A 0 0 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 1) hstar
  change compactQuaternionicStructure (A.mulVec v) = A.mulVec (compactQuaternionicStructure v)
  funext i
  fin_cases i <;> simp [compactQuaternionicStructure, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, h00, h01, h10, h11, add_comm]

/-- The standard of `SU(2)` has even multiplicity in a complex representation
equipped with a commuting real structure. -/
theorem even_finrank_compact_standard_multiplicity
    {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ CompactGroup V}
    [FiniteDimensional ℂ (Representation.IntertwiningMap compactStandard σ)]
    (C : V →ₛₗ[starRingEnd ℂ] V) (hC : ∀ g v, C (σ g v) = σ g (C v))
    (hC₂ : ∀ v, C (C v) = v) :
    Even (Module.finrank ℂ (Representation.IntertwiningMap compactStandard σ)) :=
  even_finrank_intertwiningMap_of_quaternionic_real_structure compactQuaternionicStructure C
    compactQuaternionicStructure_equivariant hC compactQuaternionicStructure_square hC₂

open scoped TensorProduct

section RealRepresentation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def complexification (ρ : Representation ℝ CompactGroup V) : Representation ℂ CompactGroup (ℂ ⊗[ℝ] V) where
  toFun g := (ρ g).baseChange ℂ
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

private def complexificationConjugation : (ℂ ⊗[ℝ] V) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℝ] V) := by
  let C : (ℂ ⊗[ℝ] V) →ₗ[ℝ] (ℂ ⊗[ℝ] V) :=
    TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id
  refine { toFun := C, map_add' := map_add C, map_smul' := ?_ }
  intro a x
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp [C, TensorProduct.smul_tmul', TensorProduct.map_tmul, smul_eq_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

@[simp] private theorem complexificationConjugation_tmul (a : ℂ) (v : V) :
    complexificationConjugation (a ⊗ₜ[ℝ] v) = (starRingEnd ℂ) a ⊗ₜ[ℝ] v := by
  simp [complexificationConjugation, TensorProduct.map_tmul]

/-- The multiplicity of the compact standard after complexifying a real
representation is even. The real structure comes from scalar extension. -/
theorem even_finrank_compact_standard_of_real_representation
    (ρ : Representation ℝ CompactGroup V)
    [FiniteDimensional ℂ (Representation.IntertwiningMap compactStandard (complexification ρ))] :
    Even (Module.finrank ℂ (Representation.IntertwiningMap compactStandard (complexification ρ))) := by
  apply even_finrank_compact_standard_multiplicity complexificationConjugation
  · intro g x
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp [complexification]
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro x
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp
    | add x y hx hy => simp only [map_add, hx, hy]

end RealRepresentation

end

end Mumford.QuaternionicDimension
