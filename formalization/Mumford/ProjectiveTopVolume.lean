import Mumford.ProjectiveExteriorContraction

/-! # The top Kähler form in normalized projective coordinates -/

namespace Mumford.ProjectiveTopVolume

open Matrix Set.powersetCard
open ProjectiveVolumeContraction

noncomputable section

variable {A : Type*} [CommRing A]

/-- The homogeneous top volume evaluated on four tangent vectors. -/
def topVolume (x : Vector (A := A)) (w : Fin 4 → Vector (A := A)) : A :=
  (columnMatrix (Fin.cons x w)).det

private theorem topVolume_add_radial (x : Vector (A := A)) (w : Fin 4 → Vector (A := A))
    (a : Fin 4 → A) : topVolume x (fun j => w j + a j • x) = topVolume x w := by
  classical
  have h (s : Finset (Fin 4)) :
      topVolume x (fun j => w j + (if j ∈ s then a j else 0) • x) = topVolume x w := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      let v : Fin 4 → Vector (A := A) := fun k => w k + (if k ∈ s then a k else 0) • x
      have hu : (fun k => w k + (if k ∈ insert j s then a k else 0) • x) =
          Function.update v j (w j + a j • x) := by
        funext k
        by_cases hk : k = j
        · subst k
          simp
        · simp [v, hk]
      rw [hu]
      change (columnMatrix (Fin.cons x (Function.update v j (w j + a j • x)))).det = _
      rw [Fin.cons_update, ← ih]
      simpa only [topVolume, Fin.cons_succ, Fin.cons_zero, v, ite_eq_right_iff, hj, ite_false, zero_smul, add_zero] using
        det_columns_add_radial (Fin.cons x v) j.succ (Fin.succ_ne_zero j) (a j)
  simpa only [Finset.mem_univ, ite_true] using h Finset.univ

/-- In every normalized chart the volume scales by the fifth inverse power
of the transition, including the radial corrections in the four derivatives. -/
theorem topVolume_chart_transition (x : Vector (A := A)) (w : Fin 4 → Vector (A := A))
    (j : Fin 5) (u : Aˣ) :
    topVolume ((↑u⁻¹ : A) • x) (fun t => chartLift x (w t) j u) =
      (↑u⁻¹ : A) ^ 5 * topVolume x w := by
  let r : A := ↑u⁻¹
  calc
    _ = topVolume (r • x) (fun t => r • w t) :=
      topVolume_add_radial (r • x) (fun t => r • w t) (fun t => -r * w t j)
    _ = _ := by
      have h : columnMatrix (Fin.cons (r • x) (fun t => r • w t)) = r • columnMatrix (Fin.cons x w) := by
        ext p q
        refine Fin.cases ?_ (fun t => ?_) q <;> simp [columnMatrix]
      simp only [topVolume, h, Matrix.det_smul, Fintype.card_fin, r]

theorem topVolume_cofactor_general (x : Vector (A := A)) (w : Fin 4 → Vector (A := A))
    (i : Fin 5) (hw : ∀ j, w j i = 0) :
    topVolume x w = (-1 : A) ^ i.val * x i * (Matrix.of (fun p q : Fin 4 => w q (i.succAbove p))).det := by
  let M := columnMatrix (Fin.cons x w)
  change M.det = _
  rw [Matrix.det_succ_row M i, Finset.sum_eq_single (0 : Fin 5)]
  · have hM : M i 0 = x i := rfl
    have hcol : (0 : Fin 5).succAbove = Fin.succ := funext Fin.zero_succAbove
    rw [hM, hcol]
    simp only [Fin.val_zero, add_zero]
    apply congrArg ((-1 : A) ^ i.val * x i * ·)
    apply congrArg Matrix.det
    ext p q
    simp [M, columnMatrix]
  · intro j _ hj
    have hM : M i j = 0 := by
      revert hj
      refine Fin.cases ?_ (fun q => ?_) j
      · exact fun hj => False.elim (hj rfl)
      · intro _
        simpa only [M, columnMatrix, Matrix.of_apply, Fin.cons_succ] using hw q
    simp only [hM, mul_zero, zero_mul]
  · simp

theorem topVolume_cofactor (x : Vector (A := A)) (w : Fin 4 → Vector (A := A))
    (i : Fin 5) (hx : x i = 1) (hw : ∀ j, w j i = 0) :
    topVolume x w = (-1 : A) ^ i.val * (Matrix.of (fun p q : Fin 4 => w q (i.succAbove p))).det := by
  rw [topVolume_cofactor_general _ _ _ hw, hx, mul_one]

theorem topVolume_coordinateTangents_at (x : Vector (A := A)) (i : Fin 5) :
    topVolume x (fun j => Pi.single (i.succAbove j) 1) = (-1 : A) ^ i.val * x i := by
  have hw (j : Fin 4) : (Pi.single (i.succAbove j) 1 : Fin 5 → A) i = 0 :=
    Pi.single_eq_of_ne (Fin.succAbove_ne i j).symm 1
  rw [topVolume_cofactor_general _ _ _ hw]
  have h : Matrix.of (fun p q : Fin 4 => (Pi.single (i.succAbove q) 1 : Fin 5 → A) (i.succAbove p)) = 1 := by
    ext p q
    simp [Matrix.one_apply, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
  rw [h, Matrix.det_one, mul_one]

/-- Evaluation of the homogeneous volume on the four ordered coordinate
tangent vectors in the chart whose pivot is normalized to one. -/
theorem topVolume_coordinateTangents (x : Vector (A := A)) (i : Fin 5) (hx : x i = 1) :
    topVolume x (fun j => Pi.single (i.succAbove j) 1) = (-1 : A) ^ i.val := by
  rw [topVolume_coordinateTangents_at, hx, mul_one]

variable (R : Type*) [CommRing R] [Algebra R A]

/-- The signed wedge of the four normalized affine coordinates. -/
def coordinateTopForm (x : Fin 5 → A) (i : Fin 5) : ⋀[A]^4 Ω[A⁄R] :=
  (-1 : A) ^ i.val •
    exteriorPower.ιMulti A 4 (fun p => KaehlerDifferential.D R A (x (i.succAbove p)))

private def evaluation (D : Fin 4 → Derivation R A A) : ⋀[A]^4 Ω[A⁄R] →ₗ[A] A :=
  exteriorPower.pairingDual A Ω[A⁄R] 4
    (exteriorPower.ιMulti A 4 (fun q => (D q).liftKaehlerDifferential))

private theorem coordinateTopForm_evaluation (x : Fin 5 → A) (i : Fin 5) (hx : x i = 1)
    (D : Fin 4 → Derivation R A A) :
    evaluation R D (coordinateTopForm R x i) = topVolume x (fun t j => D t (x j)) := by
  have hw (j : Fin 4) : D j (x i) = 0 := by rw [hx]; simp
  rw [coordinateTopForm, map_smul, smul_eq_mul, topVolume_cofactor _ _ _ hx hw]
  apply congrArg ((-1 : A) ^ i.val * ·)
  rw [evaluation, exteriorPower.pairingDual_ιMulti_ιMulti]
  apply congrArg Matrix.det
  ext a b
  change (D b).liftKaehlerDifferential (KaehlerDifferential.D R A (x (i.succAbove a))) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl

private theorem ext_of_evaluations {I : Type*} [LinearOrder I] (b : Module.Basis I A Ω[A⁄R])
    {α β : ⋀[A]^4 Ω[A⁄R]}
    (h : ∀ D : Fin 4 → Derivation R A A, evaluation R D α = evaluation R D β) : α = β := by
  apply (b.exteriorPower 4).repr.injective
  apply Finsupp.ext
  intro s
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply]
  let f : Fin 4 → Ω[A⁄R] →ₗ[A] A := b.coord ∘ ofFinEmbEquiv.symm s
  let e := KaehlerDifferential.linearMapEquivDerivation R A (M := A)
  let D : Fin 4 → Derivation R A A := e ∘ f
  have hD : (fun q => (D q).liftKaehlerDifferential) = f := funext (fun q => e.symm_apply_apply (f q))
  simpa only [evaluation, hD, exteriorPower.ιMultiDual, exteriorPower.ιMulti_family, f] using h D

/-- The transition of the actual exterior Kähler form before twisting. -/
theorem coordinateTopForm_transition {I : Type*} [LinearOrder I] (b : Module.Basis I A Ω[A⁄R])
    (x y : Fin 5 → A) (i k : Fin 5) (u : Aˣ) (hi : x i = 1) (hk : y k = 1)
    (hy : y = (↑u⁻¹ : A) • x)
    (hD : ∀ D : Derivation R A A, (fun j => D (y j)) = chartLift x (fun j => D (x j)) k u) :
    coordinateTopForm R y k = (↑u⁻¹ : A) ^ 5 • coordinateTopForm R x i := by
  apply ext_of_evaluations R b
  intro D
  rw [map_smul, smul_eq_mul, coordinateTopForm_evaluation R _ _ hk,
    coordinateTopForm_evaluation R _ _ hi]
  have hw : (fun t j => D t (y j)) = (fun t => chartLift x (fun j => D t (x j)) k u) :=
    funext (fun t => hD (D t))
  rw [hw, hy]
  exact topVolume_chart_transition x _ k u

#print axioms topVolume_chart_transition
#print axioms topVolume_coordinateTangents
#print axioms coordinateTopForm_transition

end

end Mumford.ProjectiveTopVolume
