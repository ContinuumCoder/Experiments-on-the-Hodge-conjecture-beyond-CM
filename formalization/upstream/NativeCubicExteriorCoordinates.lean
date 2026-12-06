import Mumford.QuaternionExteriorNorm
import MumfordUpstream.NativeAuxiliaryWordLinearMap
import MumfordUpstream.NativeMarkedAuxiliaryWords
import MumfordUpstream.NativeAuxiliaryAlternator
import MumfordUpstream.NativeMarkedSlotHodgeType

/-! # Determinant coordinates on the actual five Betti factors -/

namespace Mumford.QuaternionHodgeStructure

open Module Matrix OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM EmbeddingDecomposition.CM EmbeddingHodgeType.CM
open Mumford.AbelianProducts Mumford.QuaternionSector Mumford.QuaternionTriple
open scoped TensorProduct Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

variable {E K : Type} [Field E] [NumberField E] [Algebra ℚ E]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]

variable {H : WeightOneHodgeStructure (E × E)} {ε : TypeHodgeStructure.CMEmbeddingType K}
  (B : CMKnownResults.CM.HodgeRealization H) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)

private abbrev sourceH1 (j : Fin 5) :=
  (auxiliaryFactor B.abelianVariety R.abelianVariety j).variety.rationalCohomology 1

/-- Read the rational coordinates of one of the three sixfold slots. -/
def sixfoldSlotComparison (j : Fin 3) : sourceH1 B R (j.castAdd 2) ≃ₗ[ℚ] E × E := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact B.comparison.symm
  refine Fin.cases ?_ (fun j => ?_) j
  · exact B.comparison.symm
  exact Fin.cases B.comparison.symm (fun j => j.elim0) j

/-- Read the rational coordinates of one of the two elliptic slots. -/
def ellipticSlotComparison (j : Fin 2) : sourceH1 B R (j.natAdd 3) ≃ₗ[ℚ] K := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact R.comparison.symm
  exact Fin.cases R.comparison.symm (fun j => j.elim0) j

private def sixfoldSlotCoordinates (j : Fin 3) :
    Complexification (sourceH1 B R (j.castAdd 2)) →ₗ[ℂ] (Emb E → ℂ × ℂ) :=
  (coordinates E).toLinearMap.comp ((sixfoldSlotComparison B R j).toLinearMap.baseChange ℂ)

private def ellipticSlotCoordinates (j : Fin 2) :
    Complexification (sourceH1 B R (j.natAdd 3)) →ₗ[ℂ] ((K →ₐ[ℚ] ℂ) → ℂ) :=
  (fieldComplexificationEquiv K).toLinearMap.comp ((ellipticSlotComparison B R j).toLinearMap.baseChange ℂ)

private def binaryEntry (a : Fin 2) : (ℂ × ℂ) →ₗ[ℂ] ℂ :=
  if a = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ

private theorem binaryEntry_finTwoProd (a b : Fin 2) :
    binaryEntry a (Basis.finTwoProd ℂ b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [binaryEntry, Basis.finTwoProd_zero, Basis.finTwoProd_one]

private def exteriorWordColumn (labels : Fin 3 → Emb E) (w : Word) (j : Fin 3) :
    Complexification (sourceH1 B R (j.castAdd 2)) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi fun i => (binaryEntry (w i)).comp ((LinearMap.proj (labels i)).comp (sixfoldSlotCoordinates B R j))

private def exteriorWordLine (σ : K →ₐ[ℚ] ℂ) (j : Fin 2) :
    Complexification (sourceH1 B R (j.natAdd 3)) →ₗ[ℂ] ℂ :=
  (LinearMap.proj σ).comp (ellipticSlotCoordinates B R j)

/-- The exterior word coefficient uses an alternating table of the
selected sixfold coordinates and the corresponding two elliptic lines. -/
def splitExteriorWord (labels : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ) (w : Word) :
    MultilinearMap (by first | exact RingHom.id ℂ | exact ℂ) (fun j => Complexification (sourceH1 B R j)) ℂ :=
  determinantWithTwoLines (exteriorWordColumn B R labels w) (exteriorWordLine B R σ)

theorem splitExteriorWord_rational (labels : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ)
    (w : Word) (v : ∀ j, sourceH1 B R j) :
    splitExteriorWord B R labels σ w (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j) =
      (Matrix.of fun i (j : Fin 3) => labels i (if w i = 0 then
        (sixfoldSlotComparison B R j (v (j.castAdd 2))).1 else (sixfoldSlotComparison B R j (v (j.castAdd 2))).2)).det *
        ∏ j : Fin 2, σ (ellipticSlotComparison B R j (v (j.natAdd 3))) := by
  rw [splitExteriorWord, determinantWithTwoLines_apply]
  simp only [exteriorWordColumn, exteriorWordLine, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply,sixfoldSlotCoordinates,ellipticSlotCoordinates,LinearMap.baseChange_tmul,
    LinearEquiv.coe_coe,coordinates_tmul,fieldComplexificationEquiv_tmul,one_mul]
  congr 1
  congr 1
  ext i j
  by_cases hi : w i = 0 <;> simp [binaryEntry, hi]

/-- Conjugation exchanges the two normalized word formulas on rational
arguments. The formulas over the coefficient field are multilinear. -/
theorem splitExteriorWord_rational_conjugate (labels : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ)
    (w : Word) (v : ∀ j, sourceH1 B R j) :
    (Complex.conjAe.restrictScalars ℚ) (splitExteriorWord B R labels σ w (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j)) =
      splitExteriorWord B R (fun j => conjugateEmbedding (labels j)) (conjugateEmbedding σ) w
        (fun j => (1 : ℂ) ⊗ₜ[ℚ] v j) := by
  let t := Complex.conjAe.restrictScalars ℚ
  rw [splitExteriorWord_rational, splitExteriorWord_rational]
  change t _ = _
  rw [map_mul, map_prod, t.map_det]
  rfl

open Classical in
private theorem sixfoldSlotCoordinates_marked (labels : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ)
    (w : Word) (e : Fin 2 → Fin 2) (j : Fin 3) :
    sixfoldSlotCoordinates B R j (markedAuxiliarySlotFamily H B labels ε R σ
      (j.castAdd 2) (Fin.append w e (j.castAdd 2))) =
      Pi.single (labels j) (Basis.finTwoProd ℂ (w j)) := by
  classical
  rw [Fin.append_left]
  fin_cases j
  · exact markedSixfoldEigenvector_coordinates H B (labels 0) (w 0)
  · exact markedSixfoldEigenvector_coordinates H B (labels 1) (w 1)
  · exact markedSixfoldEigenvector_coordinates H B (labels 2) (w 2)

open Classical in
private theorem exteriorWordLine_marked (labels : Fin 3 → Emb E) (σ ρ : K →ₐ[ℚ] ℂ)
    (w : Word) (j : Fin 2) :
    exteriorWordLine B R ρ j (markedAuxiliarySlotFamily H B labels ε R σ (j.natAdd 3)
      (Fin.append w (fun _ : Fin 2 => 0) (j.natAdd 3))) = if ρ = σ then 1 else 0 := by
  classical
  rw [Fin.append_right]
  fin_cases j
  · change Mumford.QuadraticCompanion.ellipticBettiEvaluation ε R ρ
      (markedEllipticEigenvector ε R σ 0) = _
    rw [markedEllipticEigenvector_coordinates]
    simp [twoEllipticEmbeddings, Pi.single_apply]
  · change Mumford.QuadraticCompanion.ellipticBettiEvaluation ε R ρ
      (markedEllipticEigenvector ε R σ 0) = _
    rw [markedEllipticEigenvector_coordinates]
    simp [twoEllipticEmbeddings, Pi.single_apply]

open Classical in
/-- The marked positive basis is read exactly, while the opposite
elliptic eigenline selector vanishes on every positive word. -/
theorem splitExteriorWord_marked (labels labels' : Fin 3 → Emb E) (σ ρ : K →ₐ[ℚ] ℂ)
    (hlabels : Function.Injective labels) (h : ρ = σ → labels' = labels) (w v : Word) :
    splitExteriorWord B R labels' ρ w (fun j => markedAuxiliarySlotFamily H B labels ε R σ j
      (Fin.append v (fun _ : Fin 2 => 0) j)) = if ρ = σ ∧ w = v then 1 else 0 := by
  rw [splitExteriorWord, determinantWithTwoLines_apply]
  simp only [exteriorWordLine_marked]
  by_cases he : ρ = σ
  · subst ρ
    have h' : labels' = labels := h rfl
    subst labels'
    simp only [ite_true, Finset.prod_const_one, mul_one, true_and]
    have hM : (Matrix.of fun i (j : Fin 3) => exteriorWordColumn B R labels w j
        (markedAuxiliarySlotFamily H B labels ε R σ (j.castAdd 2)
          (Fin.append v (fun _ : Fin 2 => 0) (j.castAdd 2))) i) =
        Matrix.diagonal (fun i : Fin 3 => if w i = v i then (1 : ℂ) else 0) := by
      ext i j
      simp only [Matrix.of_apply, exteriorWordColumn, LinearMap.pi_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, sixfoldSlotCoordinates_marked, Pi.single_apply, hlabels.eq_iff, Matrix.diagonal_apply]
      split
      · rename_i h
        subst j
        exact binaryEntry_finTwoProd _ _
      · simp
    rw [hM, det_diagonal]
    by_cases hw : w = v
    · subst w
      simp
    · rw [ite_eq_right hw]
      have hh : ∃ i, w i ≠ v i := by
        by_contra! q
        exact hw (funext q)
      obtain ⟨i, hi⟩ := hh
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  · simp [he]

#print axioms splitExteriorWord_rational
#print axioms splitExteriorWord_marked

abbrev permutedExteriorCubeSlots (π : Equiv.Perm (Fin 3))
    (v : ∀ j, Complexification (sourceH1 B R j)) :=
  permutedNativeSlots ℂ 4 (auxiliaryFactor B.abelianVariety R.abelianVariety)
    (auxiliaryCubePermutation π) (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π) v

private abbrev cubeSlotCast (π : Equiv.Perm (Fin 3)) (j : Fin 5) :
    Complexification (sourceH1 B R j) ≃
      Complexification (sourceH1 B R (auxiliaryCubePermutation π j)) :=
  Equiv.cast (congrArg (fun A : AbelianVariety => Complexification (A.variety.rationalCohomology 1))
    (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π j).symm)

private theorem sixfoldSlotCoordinates_permuted (π : Equiv.Perm (Fin 3))
    (v : ∀ j, Complexification (sourceH1 B R j)) (i : Fin 3) :
    sixfoldSlotCoordinates B R (π i) (permutedExteriorCubeSlots B R π v ((π i).castAdd 2)) =
      sixfoldSlotCoordinates B R i (v (i.castAdd 2)) := by
  have h := Equiv.piCongr_apply_apply
    (W := fun j => Complexification (sourceH1 B R j)) (Z := fun j => Complexification (sourceH1 B R j))
    (auxiliaryCubePermutation π) (cubeSlotCast B R π) v (i.castAdd 2)
  have ht (j k : Fin 3)
      (e : auxiliaryFactor B.abelianVariety R.abelianVariety (k.castAdd 2) =
        auxiliaryFactor B.abelianVariety R.abelianVariety (j.castAdd 2))
      (x : Complexification (sourceH1 B R (j.castAdd 2))) :
      sixfoldSlotCoordinates B R k (Equiv.cast (congrArg (fun A : AbelianVariety =>
        Complexification (A.variety.rationalCohomology 1)) e.symm) x) =
        sixfoldSlotCoordinates B R j x := by
    fin_cases j <;> fin_cases k <;> rfl
  have transfer (j : Fin 5) (hj : j = (π i).castAdd 2)
      (e : auxiliaryFactor B.abelianVariety R.abelianVariety j =
        auxiliaryFactor B.abelianVariety R.abelianVariety (i.castAdd 2))
      (hx : permutedExteriorCubeSlots B R π v j = (Equiv.cast (congrArg (fun A : AbelianVariety =>
        Complexification (A.variety.rationalCohomology 1)) e.symm)) (v (i.castAdd 2))) :
      sixfoldSlotCoordinates B R (π i) (permutedExteriorCubeSlots B R π v ((π i).castAdd 2)) =
        sixfoldSlotCoordinates B R i (v (i.castAdd 2)) := by
    subst j
    exact (congrArg (sixfoldSlotCoordinates B R (π i)) hx).trans (ht i (π i) e _)
  exact transfer _ (auxiliaryCubePermutation_castAdd π i)
    (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π (i.castAdd 2)) h

private theorem ellipticSlotCoordinates_permuted (π : Equiv.Perm (Fin 3))
    (v : ∀ j, Complexification (sourceH1 B R j)) (i : Fin 2) :
    ellipticSlotCoordinates B R i (permutedExteriorCubeSlots B R π v (i.natAdd 3)) =
      ellipticSlotCoordinates B R i (v (i.natAdd 3)) := by
  have h := Equiv.piCongr_apply_apply
    (W := fun j => Complexification (sourceH1 B R j)) (Z := fun j => Complexification (sourceH1 B R j))
    (auxiliaryCubePermutation π) (cubeSlotCast B R π) v (i.natAdd 3)
  have transfer (j : Fin 5) (hj : j = i.natAdd 3)
      (e : auxiliaryFactor B.abelianVariety R.abelianVariety j =
        auxiliaryFactor B.abelianVariety R.abelianVariety (i.natAdd 3))
      (hx : permutedExteriorCubeSlots B R π v j = (Equiv.cast (congrArg (fun A : AbelianVariety =>
        Complexification (A.variety.rationalCohomology 1)) e.symm)) (v (i.natAdd 3))) :
      ellipticSlotCoordinates B R i (permutedExteriorCubeSlots B R π v (i.natAdd 3)) =
        ellipticSlotCoordinates B R i (v (i.natAdd 3)) := by
    subst j
    exact congrArg (ellipticSlotCoordinates B R i) hx
  exact transfer _ (auxiliaryCubePermutation_natAdd π i)
    (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π (i.natAdd 3)) h

/-- The normalized word determinant takes the sign of the permutation of
the three sixfold factors. Both elliptic coordinates are fixed. -/
theorem splitExteriorWord_permuted (labels : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ)
    (w : Word) (π : Equiv.Perm (Fin 3)) (v : ∀ j, Complexification (sourceH1 B R j)) :
    splitExteriorWord B R labels σ w (permutedExteriorCubeSlots B R π v) =
      π.sign • splitExteriorWord B R labels σ w v := by
  simp only [splitExteriorWord, determinantWithTwoLines_apply]
  have he (j : Fin 3) : sixfoldSlotCoordinates B R j (permutedExteriorCubeSlots B R π v (j.castAdd 2)) =
      sixfoldSlotCoordinates B R (π.symm j) (v ((π.symm j).castAdd 2)) := by
    let q (j : Fin 3) := sixfoldSlotCoordinates B R j (permutedExteriorCubeSlots B R π v (j.castAdd 2))
    have h := sixfoldSlotCoordinates_permuted B R π v (π.symm j)
    change q (π (π.symm j)) = _ at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  let M := Matrix.of fun i (j : Fin 3) => exteriorWordColumn B R labels w j (v (j.castAdd 2)) i
  have hm : (Matrix.of fun i (j : Fin 3) => exteriorWordColumn B R labels w j
      (permutedExteriorCubeSlots B R π v (j.castAdd 2)) i) = M.submatrix id π.symm := by
    ext i j
    simp only [Matrix.of_apply, exteriorWordColumn, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.submatrix_apply, M, id_eq, he]
  rw [hm, Matrix.det_permute', Equiv.Perm.sign_symm]
  simp only [exteriorWordLine, LinearMap.comp_apply, ellipticSlotCoordinates_permuted,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, mul_assoc, M]

#print axioms splitExteriorWord_permuted

set_option maxHeartbeats 500000 in
/-- Permuting the three sixfold copies moves their marked labels and
binary coordinates together, while both elliptic coordinates stay fixed. -/
theorem permutedExteriorCubeSlots_marked (π : Equiv.Perm (Fin 3))
    (labels : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ) (w : Word) (e : Fin 2 → Fin 2) :
    permutedExteriorCubeSlots B R π (fun j => markedAuxiliarySlotFamily H B labels ε R σ j (Fin.append w e j)) =
      fun j => markedAuxiliarySlotFamily H B (labels ∘ π.symm) ε R σ j (Fin.append (w ∘ π.symm) e j) := by
  classical
  let v := fun j => markedAuxiliarySlotFamily H B labels ε R σ j (Fin.append w e j)
  let u := fun j => markedAuxiliarySlotFamily H B (labels ∘ π.symm) ε R σ j (Fin.append (w ∘ π.symm) e j)
  funext i
  obtain ⟨i,rfl⟩ := (auxiliaryCubePermutation π).surjective i
  have h := Equiv.piCongr_apply_apply
    (W := fun j => Complexification (sourceH1 B R j)) (Z := fun j => Complexification (sourceH1 B R j))
    (auxiliaryCubePermutation π) (cubeSlotCast B R π) v i
  refine h.trans ?_
  let C := auxiliaryFactor B.abelianVariety R.abelianVariety
  let J (a : AbelianVariety) := Complexification (a.variety.rationalCohomology 1)
  change (Equiv.cast (congrArg J (auxiliaryCubePermutation_preserves_factor
    B.abelianVariety R.abelianVariety π i).symm)) (v i) = u (auxiliaryCubePermutation π i)
  have hcast (a k : Fin 3) (g : C (k.castAdd 2) = C (a.castAdd 2))
      (hℓ : (labels ∘ π.symm) k = labels a) (hw : (w ∘ π.symm) k = w a) :
      (Equiv.cast (congrArg J g.symm)) (v (a.castAdd 2)) = u (k.castAdd 2) := by
    simp only [v, u, Fin.append_left]
    fin_cases a <;> fin_cases k
    all_goals
      change markedSixfoldEigenvector H B (labels _) (w _) =
        markedSixfoldEigenvector H B ((labels ∘ π.symm) _) ((w ∘ π.symm) _)
      exact congrArg₂ (markedSixfoldEigenvector H B) hℓ.symm hw.symm
  refine Fin.addCases (m := 3) (n := 2) ?_ ?_ i
  · intro j
    have ht (k : Fin 5) (hk : k = (π j).castAdd 2) (g : C k = C (j.castAdd 2)) :
        (Equiv.cast (congrArg J g.symm)) (v (j.castAdd 2)) = u k := by
      subst k
      exact hcast j (π j) g (by simp) (by simp)
    exact ht _ (auxiliaryCubePermutation_castAdd π j)
      (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π _)
  · intro j
    have ht (k : Fin 5) (hk : k = j.natAdd 3) (g : C k = C (j.natAdd 3)) :
        (Equiv.cast (congrArg J g.symm)) (v (j.natAdd 3)) = u k := by
      subst k
      simp only [v, u, Fin.append_right]
      fin_cases j <;> rfl
    exact ht _ (auxiliaryCubePermutation_natAdd π j)
      (auxiliaryCubePermutation_preserves_factor B.abelianVariety R.abelianVariety π _)

#print axioms permutedExteriorCubeSlots_marked

section MarkedVectors

variable [NumberField.IsCMField E]

private abbrev markedHodge (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

variable (m : MarkedPeriod E) (B₀ : CMKnownResults.CM.HodgeRealization (markedHodge m))

private theorem binaryEntry_apply (i : Fin 2) (x : ℂ × ℂ) :
    binaryEntry i x = (![x.1, x.2] : Fin 2 → ℂ) i := by
  fin_cases i <;> rfl

open Classical in
private theorem sixfoldSlotCoordinates_vector (labels : Fin 3 → Emb E) (σ : K →ₐ[ℚ] ℂ)
    (x : Fin 3 → ℂ × ℂ) (j : Fin 3) :
    sixfoldSlotCoordinates B₀ R j (orientedMarkedAuxiliarySlots m B₀ labels ε R σ true x (j.castAdd 2)) =
      Pi.single (labels j) (x j) := by
  fin_cases j
  all_goals
    change realizationCoordinateEquiv _ _ ((realizationCoordinateEquiv _ _).symm _) = _
    exact LinearEquiv.apply_symm_apply _ _

open Classical in
private theorem exteriorWordLine_vector (labels : Fin 3 → Emb E) (σ ρ : K →ₐ[ℚ] ℂ)
    (x : Fin 3 → ℂ × ℂ) (j : Fin 2) :
    exteriorWordLine B₀ R ρ j (orientedMarkedAuxiliarySlots m B₀ labels ε R σ true x (j.natAdd 3)) =
      if ρ = σ then 1 else 0 := by
  fin_cases j
  all_goals
    change Mumford.QuadraticCompanion.ellipticBettiEvaluation ε R ρ
      (markedEllipticEigenvector ε R σ 0) = _
    rw [markedEllipticEigenvector_coordinates]
    simp [twoEllipticEmbeddings, Pi.single_apply]

open Classical in
/-- On a decomposable positively oriented word, the determinant reads
the product of the binary coordinates of its three embedding factors. -/
theorem splitExteriorWord_marked_vectors (labels labels' : Fin 3 → Emb E) (σ ρ : K →ₐ[ℚ] ℂ)
    (hlabels : Function.Injective labels) (h : ρ = σ → labels' = labels) (w : Word) (x : Fin 3 → ℂ × ℂ) :
    splitExteriorWord B₀ R labels' ρ w (orientedMarkedAuxiliarySlots m B₀ labels ε R σ true x) =
      if ρ = σ then ∏ i, (![ (x i).1, (x i).2] : Fin 2 → ℂ) (w i) else 0 := by
  rw [splitExteriorWord, determinantWithTwoLines_apply]
  simp only [exteriorWordLine_vector]
  by_cases he : ρ = σ
  · subst ρ
    have h' : labels' = labels := h rfl
    subst labels'
    simp only [ite_true, Finset.prod_const_one, mul_one]
    have hM : (Matrix.of fun i (j : Fin 3) => exteriorWordColumn B₀ R labels w j
        (orientedMarkedAuxiliarySlots m B₀ labels ε R σ true x (j.castAdd 2)) i) =
        Matrix.diagonal (fun i : Fin 3 => (![ (x i).1, (x i).2] : Fin 2 → ℂ) (w i)) := by
      ext i j
      simp only [Matrix.of_apply, exteriorWordColumn, LinearMap.pi_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, sixfoldSlotCoordinates_vector, Pi.single_apply, hlabels.eq_iff, Matrix.diagonal_apply]
      split
      · rename_i h
        subst j
        exact binaryEntry_apply _ _
      · simp
    rw [hM, det_diagonal]
  · simp [he]

#print axioms splitExteriorWord_marked_vectors

end MarkedVectors

end

end Mumford.QuaternionHodgeStructure
