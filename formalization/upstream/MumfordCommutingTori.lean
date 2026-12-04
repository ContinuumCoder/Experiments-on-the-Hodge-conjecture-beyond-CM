import MumfordUpstream.MumfordPowerHodge
import Mumford.WordDiagonalCentralizer

/-! # The diagonal algebra in the commutative Mumford period -/

namespace Mumford.HodgeCircle

open Matrix Module Mumford.PowerTensorCoordinates Mumford.RankOneTorusContraction
open Mumford.WordDiagonalCentralizer
open Mumford.AbelianPowerHodge (singleWordBasis singleWordBasis_apply)
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped MatrixGroups

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private abbrev SL₂ := SL(2, ℂ)
private abbrev GaloisCoeff := ℂ ≃ₐ[ℚ] ℂ
private abbrev Word := FactorWord
private def two : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)

variable {U ι : Type*} [AddCommGroup U] [Module ℚ U] [Fintype ι] [LinearOrder ι]

private theorem transport_two (σ : GaloisCoeff) (π : Equiv.Perm (Fin 3))
    (P : Fin 3 → SL₂) (i : Fin 3) :
    transportSplitTensor σ π P (Pi.mulSingle i (diagonalUnit two)) =
      Pi.mulSingle (π i) (P (π i) * diagonalUnit two * (P (π i))⁻¹) := by
  have he : SpecialLinearGroup.map σ.toRingHom (diagonalUnit two) = diagonalUnit two := by
    apply Subtype.ext
    change σ.toRingHom.mapMatrix (diagonalUnit two).val = _
    rw [SpecialLinearGroup.diag2_coe']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [two, map_ofNat]
  funext j
  by_cases h : j = π i
  · subst j
    change P (π i) * SpecialLinearGroup.map σ.toRingHom ((Pi.mulSingle i (diagonalUnit two) : Fin 3 → SL₂)
      (π.symm (π i))) * (P (π i))⁻¹ = _
    rw [π.symm_apply_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, he]
  · have h' : π.symm j ≠ i := fun hh => h (by rw [← hh, π.apply_symm_apply])
    change P j * SpecialLinearGroup.map σ.toRingHom ((Pi.mulSingle i (diagonalUnit two) : Fin 3 → SL₂)
      (π.symm j)) * (P j)⁻¹ = _
    rw [Pi.mulSingle_eq_of_ne h', Pi.mulSingle_eq_of_ne h]
    simp

private theorem active_two_on_words (b : Basis Word ℂ (Complexification U)) (i : Fin 3) (w : Word) :
    tensorStandardRepresentation (singleWordBasis b) (Pi.mulSingle i (diagonalUnit two)) (b w) =
      (if w i = 0 then (2 : ℂ) else 2⁻¹) • b w := by
  let d (l : Fin 3) (j : Fin 2) : ℂ := if l = i then (if j = 0 then 2 else 2⁻¹) else 1
  have hd (l : Fin 3) : ((Pi.mulSingle i (diagonalUnit two) : Fin 3 → SL₂) l).val = Matrix.diagonal (d l) := by
    by_cases h : l = i
    · subst l
      rw [Pi.mulSingle_eq_same, SpecialLinearGroup.diag2_coe]
      refine congrArg Matrix.diagonal (funext fun j => ?_)
      fin_cases j <;> simp [d, two]
    · rw [Pi.mulSingle_eq_of_ne h]
      simp [d, h]
  have h := factorwiseAction_diagonal_basis (singleWordBasis b) d (PUnit.unit) w
  simp only [singleWordBasis_apply] at h
  change factorwiseAction (singleWordBasis b) (fun l => ((Pi.mulSingle i (diagonalUnit two) :
    Fin 3 → SL₂) l).val) (b w) = _
  simp_rw [hd]
  rw [h, Finset.prod_eq_single i]
  · simp [d]
  · intro l _ h
    simp [d, h]
  · simp

private def bMat (b₀ : Basis ι ℚ U) (b : Basis Word ℂ (Complexification U)) (g : Fin 3 → SL₂) :
    Matrix ι ι ℂ := endomorphismMatrix (b₀.baseChange ℂ) (tensorStandardRepresentation (singleWordBasis b) g).toLinearMap

private theorem bMat_mem_conjugates (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis Word ℂ (Complexification U)) (active : Fin 3)
    (hTyped : ∀ w, b w ∈ H.signSubspace (decide (w active = 0)))
    (σ : GaloisCoeff) (π : Equiv.Perm (Fin 3)) (P : Fin 3 → SL₂)
    (hCoord : ∀ g, bMat b₀ b (transportSplitTensor σ π P g) = σ.toRingHom.mapMatrix (bMat b₀ b g)) :
    bMat b₀ b (Pi.mulSingle (π active) (P (π active) * diagonalUnit two * (P (π active))⁻¹)) ∈
      conjugatesOfCircle H b₀ := by
  let g : Fin 3 → SL₂ := Pi.mulSingle active (diagonalUnit two)
  have hAct : tensorStandardRepresentation (singleWordBasis b) g = weightOneEquiv H two :=
    tensorStandardRepresentation_active_eq_weightOneEquiv H (singleWordBasis b) active
      (fun _ w => by simpa using hTyped w) two
  have h := hCoord g
  rw [transport_two] at h
  change bMat b₀ b (Pi.mulSingle (π active) (P (π active) * diagonalUnit two * (P (π active))⁻¹)) =
    σ.toRingHom.mapMatrix (bMat b₀ b g) at h
  unfold bMat at h
  rw [hAct] at h
  exact ⟨⟨σ, two⟩, h.symm⟩

private theorem hodgeType_of_twoEigenvalue (H : WeightOneHodgeStructure U) (ε : Bool)
    (x : Complexification U) (hx : weightOneEquiv H two x = (if ε then (2 : ℂ) else 2⁻¹) • x) :
    x ∈ H.signSubspace ε := by
  have hS : x ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hS
  change weightOneAction H two (u + w) = _ at hx
  have hU : weightOneAction H two u = (2 : ℂ) • u := by
    rw [weightOneAction_of_type H two true u hu]
    simp [SignSwitch.CM.signValue, two]
  have hW : weightOneAction H two w = ((2 : ℂ)⁻¹) • w := by
    rw [weightOneAction_of_type H two false w hw]
    simp [SignSwitch.CM.signValue, two]
  rw [map_add, hU, hW, smul_add] at hx
  cases ε
  · change (2 : ℂ) • u + ((2 : ℂ)⁻¹) • w = ((2 : ℂ)⁻¹) • u + ((2 : ℂ)⁻¹) • w at hx
    have he := add_right_cancel hx
    have hz : ((2 : ℂ) - 2⁻¹) • u = 0 := by rw [sub_smul, he, sub_self]
    have hz' : u = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    change u + w ∈ H.antiholomorphic
    simpa [hz'] using hw
  · change (2 : ℂ) • u + ((2 : ℂ)⁻¹) • w = (2 : ℂ) • u + (2 : ℂ) • w at hx
    have he := add_left_cancel hx
    have hz : (((2 : ℂ)⁻¹) - 2) • w = 0 := by rw [sub_smul, he, sub_self]
    have hz' : w = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    change u + w ∈ H.holomorphic
    simpa [hz'] using hu

/-- For a set of commuting coefficient orbits of the Hodge circle and
transitive cubic transport, its centralizer in the rational-coordinate
matrix algebra is conjugate over `ℂ` to the full eight-word diagonal
algebra. The basis can be chosen by actual independent factor gauges. -/
theorem exists_word_basis_of_commuting_orbit (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis Word ℂ (Complexification U)) (active : Fin 3)
    (hTyped : ∀ w, b w ∈ H.signSubspace (decide (w active = 0)))
    (π : GaloisCoeff → Equiv.Perm (Fin 3)) (P : GaloisCoeff → Fin 3 → SL₂)
    (hCoord : ∀ σ g, bMat b₀ b (transportSplitTensor σ (π σ) (P σ) g) = σ.toRingHom.mapMatrix (bMat b₀ b g))
    (hTransitive : ∀ i, ∃ σ, π σ active = i)
    (hComm : ∀ X ∈ conjugatesOfCircle H b₀, ∀ Y ∈ conjugatesOfCircle H b₀, Commute X Y) :
    ∃ d : Basis Word ℂ (Complexification U),
      (∀ w, d w ∈ H.signSubspace (decide (w active = 0))) ∧
      let M := (LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm.trans (LinearMap.toMatrixAlgEquiv d)
      ∀ T : Matrix ι ι ℂ, (∀ X ∈ conjugatesOfCircle H b₀, Commute X T) ↔
        M T = Matrix.diagonal (fun w => M T w w) := by
  classical
  choose s hs using hTransitive
  let q (i : Fin 3) : SL₂ := if i = active then 1 else P (s i) i
  let Rep := tensorStandardRepresentation (singleWordBasis b)
  let Tq := Rep q
  let d := b.map Tq
  let M := (LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm.trans (LinearMap.toMatrixAlgEquiv d)
  let Orb := conjugatesOfCircle H b₀
  let S := M '' Orb
  have hS (i : Fin 3) : oneCoordinateDiagonal (2 : ℂ) 2⁻¹ i ∈ S := by
    let gi : Fin 3 → SL₂ := Pi.mulSingle i (diagonalUnit two)
    let ki : Fin 3 → SL₂ := Pi.mulSingle i (q i * diagonalUnit two * (q i)⁻¹)
    have hk : ki = q * gi * q⁻¹ := by
      funext j
      by_cases h : j = i
      · subst j
        simp [ki, gi]
      · simp [ki, gi, Pi.mulSingle_eq_of_ne h]
    have hOrbit : bMat b₀ b ki ∈ Orb := by
      by_cases h : i = active
      · subst i
        have hA := tensorStandardRepresentation_active_eq_weightOneEquiv H (singleWordBasis b) active
          (fun _ w => by simpa using hTyped w) two
        change Rep (Pi.mulSingle active (diagonalUnit two)) = weightOneEquiv H two at hA
        unfold bMat
        simp only [ki, q, ite_eq_left rfl, one_mul, inv_one, mul_one]
        rw [hA]
        exact ⟨⟨AlgEquiv.refl, two⟩, rfl⟩
      · have hO := bMat_mem_conjugates H b₀ b active hTyped (s i) (π (s i)) (P (s i)) (hCoord (s i))
        rw [hs i] at hO
        simpa [ki, q, h] using hO
    refine ⟨bMat b₀ b ki, hOrbit, ?_⟩
    have hMat (g : Fin 3 → SL₂) : bMat b₀ b g = LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ) (Rep g).toLinearMap := by
      ext x y
      exact (LinearMap.toMatrixAlgEquiv_apply _ _ _ _).symm
    rw [hMat]
    change LinearMap.toMatrixAlgEquiv d
      ((LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm
        (LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ) (Rep ki).toLinearMap)) = _
    rw [AlgEquiv.symm_apply_apply]
    ext x y
    rw [LinearMap.toMatrixAlgEquiv_apply]
    have he : Rep ki * Rep q = Rep q * Rep gi := by
      rw [← map_mul, ← map_mul, hk]
      simp [mul_assoc]
    have hy : d y = Rep q (b y) := by simp [d, Tq]
    have hz : Rep ki (d y) = (if y i = 0 then (2 : ℂ) else 2⁻¹) • d y := by
      rw [hy]
      change (Rep ki * Rep q) (b y) = _
      rw [he]
      change Rep q (Rep gi (b y)) = _
      rw [active_two_on_words b i y, map_smul]
    change d.repr (Rep ki (d y)) x = _
    rw [hz, map_smul, Basis.repr_self]
    by_cases h : x = y
    · subst x
      by_cases hw : y i = 0 <;> simp [oneCoordinateDiagonal, hw]
    · by_cases hw : y i = 0 <;> simp [oneCoordinateDiagonal, hw, h]
  have hSC : ∀ X ∈ S, ∀ Y ∈ S, Commute X Y := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact (hComm X hX Y hY).map M
  have hd (w : Word) : d w ∈ H.signSubspace (decide (w active = 0)) := by
    apply hodgeType_of_twoEigenvalue H
    let g₀ : Fin 3 → SL₂ := Pi.mulSingle active (diagonalUnit two)
    have hA : Rep g₀ = weightOneEquiv H two :=
      tensorStandardRepresentation_active_eq_weightOneEquiv H (singleWordBasis b) active
        (fun _ v => by simpa using hTyped v) two
    have hC : g₀ * q = q * g₀ := by
      funext i
      by_cases hi : i = active
      · subst i
        simp [q, g₀]
      · simp [g₀, Pi.mulSingle_eq_of_ne hi]
    have he : Rep g₀ * Rep q = Rep q * Rep g₀ := by rw [← map_mul, ← map_mul, hC]
    rw [← hA, show d w = Rep q (b w) by simp [d, Tq]]
    change (Rep g₀ * Rep q) (b w) = _
    rw [he]
    change Rep q (Rep g₀ (b w)) = _
    rw [active_two_on_words b active w, map_smul]
    simp
  refine ⟨d, hd, fun T => ?_⟩
  rw [← centralizer_eq_diagonal (2 : ℂ) 2⁻¹ (by norm_num) S hS hSC (M T)]
  constructor
  · rintro h _ ⟨X, hX, rfl⟩
    exact (h X hX).map M
  · intro h X hX
    have h' := h (M X) ⟨X, hX, rfl⟩
    apply M.injective
    rw [map_mul, map_mul]
    exact h'

#print axioms exists_word_basis_of_commuting_orbit

end

end Mumford.HodgeCircle
