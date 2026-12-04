import MumfordUpstream.MumfordSquareMiddleAction
import MumfordUpstream.AbelianPowerHodgeGroup

/-! Hodge classes in bidegree `(2,2)` and their exterior-square operators. -/

namespace Mumford.MumfordSquare

open CategoryTheory Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord factorAction)
open Mumford.ExteriorTensor Mumford.ExteriorInvariants Mumford.BalancedInvariants Mumford.SlotInvariants
open Mumford.GeometricCorrespondences Mumford.HodgeCircle
open Mumford.ActualDivisorSquare
open Mumford.PowerTensorCoordinates (factorwiseAction)
open Mumford.AbelianPowerHodge Mumford.AbelianProducts
open Mumford.Betti (pullback)
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- Actual rational Hodge classes in the middle Künneth summand of the square. -/
def squareMiddleHodgeClasses (A : AbelianVariety) : Submodule ℚ ((square A).rationalCohomology 4) :=
  (square A).rationalHodgeClasses 2 ⊓ (nativeSquareExternal22 A).range

variable (K : Type*) [Field K] [Algebra ℚ K]

private theorem middleSubtype_baseChange_mem_range (A : AbelianVariety)
    (x : K ⊗[ℚ] squareMiddleHodgeClasses A) :
    ((squareMiddleHodgeClasses A).subtype.baseChange K) x ∈ ((nativeSquareExternal22 A).baseChange K).range := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨z, hz⟩ := y.property.2
    exact ⟨a ⊗ₜ[ℚ] z, by simp only [LinearMap.baseChange_tmul, hz, Submodule.subtype_apply]⟩
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

private def middleExteriorTensor (A : AbelianVariety) {H : HodgeOne A} (C : CupComparison A H)
    {ι : Type*} [LinearOrder ι] (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) :
    (K ⊗[ℚ] (square A).rationalCohomology 4) →ₗ[K]
      ((⋀[K]^2 (extendedH1 K A)) ⊗[K] (⋀[K]^2 (extendedH1 K A))) :=
  let L := (abelianScalarExterior (K := K) C 2 b₀).symm.toLinearMap
  (TensorProduct.map L L).comp (squareKunneth22OverField K A)

private def exteriorTensorToMiddle (A : AbelianVariety) {H : HodgeOne A} (C : CupComparison A H)
    {ι : Type*} [LinearOrder ι] (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) :
    ((⋀[K]^2 (extendedH1 K A)) ⊗[K] (⋀[K]^2 (extendedH1 K A))) →ₗ[K]
      K ⊗[ℚ] (square A).rationalCohomology 4 :=
  let L := (abelianScalarExterior (K := K) C 2 b₀).toLinearMap
  (squareExternal22OverField K A).comp (TensorProduct.map L L)

private theorem middleExteriorTensor_exteriorTensorToMiddle (A : AbelianVariety) {H : HodgeOne A}
    (C : CupComparison A H) {ι : Type*} [LinearOrder ι]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (t : (⋀[K]^2 (extendedH1 K A)) ⊗[K] (⋀[K]^2 (extendedH1 K A))) :
    middleExteriorTensor K A C b₀ (exteriorTensorToMiddle K A C b₀ t) = t := by
  simp only [middleExteriorTensor, exteriorTensorToMiddle, LinearMap.comp_apply, squareKunneth22OverField_external]
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  | add u v hu hv => simp only [map_add, hu, hv]

private theorem exteriorTensorToMiddle_middleExteriorTensor (A : AbelianVariety) {H : HodgeOne A}
    (C : CupComparison A H) {ι : Type*} [LinearOrder ι]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1))
    {x : K ⊗[ℚ] (square A).rationalCohomology 4} (hx : x ∈ ((nativeSquareExternal22 A).baseChange K).range) :
    exteriorTensorToMiddle K A C b₀ (middleExteriorTensor K A C b₀ x) = x := by
  obtain ⟨y, rfl⟩ := hx
  let D := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
    (A.variety.rationalCohomology 2) (A.variety.rationalCohomology 2)
  let L := abelianScalarExterior (K := K) C 2 b₀
  have h : exteriorTensorToMiddle K A C b₀ ((TensorProduct.congr L.symm L.symm) (D y)) =
      ((nativeSquareExternal22 A).baseChange K) y := by
    simp only [exteriorTensorToMiddle, LinearMap.comp_apply]
    change squareExternal22OverField K A ((TensorProduct.congr L L) ((TensorProduct.congr L.symm L.symm) (D y))) = _
    rw [show TensorProduct.congr L.symm L.symm = (TensorProduct.congr L L).symm by rfl,
      LinearEquiv.apply_symm_apply]
    simp only [squareExternal22OverField, LinearMap.comp_apply, LinearEquiv.coe_coe, D, LinearEquiv.symm_apply_apply]
  rw [← h, middleExteriorTensor_exteriorTensorToMiddle]

private theorem middleSplitAction_fixed (k : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {H : HodgeOne A} {J : HodgeOne (abelianProduct A A)}
    (C : CupComparison A H) (C₄ : CupComparison (abelianProduct A A) J)
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianProduct A A).h1Holomorphic)
    (j₂ : J.antiholomorphic = (abelianProduct A A).h1Antiholomorphic)
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder (Fin 2 × ι)]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A)
    (hS : ∀ x, extendCoefficients k _ (factorAction b M x) = S (extendCoefficients k _ x))
    (hgroup : S ∈ rationalAlgebraicHodgeGroup H b₀)
    (x : K ⊗[ℚ] squareMiddleHodgeClasses A) :
    let R := exteriorPower.map 2 (factorAction b M)
    let z := ((squareMiddleHodgeClasses A).subtype.baseChange K) x
    TensorProduct.map R R (middleExteriorTensor K A C b₀ z) = middleExteriorTensor K A C b₀ z := by
  dsimp only
  let D := squareMiddleHodgeClasses A
  let b₄ := powerRationalH1Basis A 1 b₀
  let Q := factorwiseAction (powerH1Basis A 1 b) M
  let P := factorAction b M
  let Q' := powerDiagonal A 1 S
  have hG := powerDiagonal_mem_hodge_group A 1 H J h₁ h₂ j₁ j₂ b₀ S hgroup
  have hQ := powerDiagonal_extend_intertwining k A 1 b M S hS
  have hF : cohomologyAction C₄ 4 b₄ Q (D.subtype.baseChange K x) = D.subtype.baseChange K x := by
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      have hy : (square A).IsRationalHodgeClass 2 y.val := ((square A).mem_rationalHodgeClasses 2 _).mp y.property.1
      have ht := splitAction_fixes_hodge_of_algebraic_group C₄ b₄ k Q Q' hQ hG 2 y.val hy
      rw [LinearMap.baseChange_tmul, Submodule.subtype_apply,
        show a ⊗ₜ[ℚ] y.val = a • ((1 : K) ⊗ₜ[ℚ] y.val) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        map_smul, ht]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hFirst (t : extendedH1 K A) :
      Q ((pullback (nativeProductFst A.variety A.variety) 1).baseChange K t) =
        (pullback (nativeProductFst A.variety A.variety) 1).baseChange K (P t) :=
    factorwise_squareProjection A b M 0 t
  have hSecond (t : extendedH1 K A) :
      Q ((pullback (nativeProductSnd A.variety A.variety) 1).baseChange K t) =
        (pullback (nativeProductSnd A.variety A.variety) 1).baseChange K (P t) := by
    have he : factorProjection 1 (fun _ => A) (1 : Fin 2) = nativeProductSnd A.variety A.variety := Category.comp_id _
    have h := factorwise_squareProjection A b M (1 : Fin 2) t
    dsimp only at h
    rw [he] at h
    exact h
  let z := D.subtype.baseChange K x
  let T := exteriorTensorToMiddle K A C b₀
  let w := middleExteriorTensor K A C b₀ z
  have hz : T w = z := exteriorTensorToMiddle_middleExteriorTensor K A C b₀ (middleSubtype_baseChange_mem_range K A x)
  have ht : cohomologyAction C₄ 4 b₄ Q (T w) = T (TensorProduct.map (exteriorPower.map 2 P) (exteriorPower.map 2 P) w) :=
    squareExternal22_equivariant K A C C₄ b₀ b₄ P Q hFirst hSecond w
  have hF' : cohomologyAction C₄ 4 b₄ Q z = z := hF
  rw [hz, hF'] at ht
  have hback := congrArg (middleExteriorTensor K A C b₀) ht.symm
  simpa only [T, middleExteriorTensor_exteriorTensorToMiddle] using hback

/-- The actual rational Hodge classes in the middle Künneth summand have
dimension at most four whenever the original `H¹` carries the split action. -/
theorem squareMiddle_hodge_finrank_le_four (k : K →ₐ[ℚ] ℂ) (A : AbelianVariety)
    {H : HodgeOne A} {J : HodgeOne (abelianProduct A A)}
    (C : CupComparison A H) (C₄ : CupComparison (abelianProduct A A) J)
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianProduct A A).h1Holomorphic)
    (j₂ : J.antiholomorphic = (abelianProduct A A).h1Antiholomorphic)
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder (Fin 2 × ι)]
    (b₀ : Basis ι ℚ (A.variety.rationalCohomology 1)) (b : Basis FactorWord K (extendedH1 K A))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, extendCoefficients k _ (factorAction b M x) = S (extendCoefficients k _ x)) ∧
        S ∈ rationalAlgebraicHodgeGroup H b₀) :
    Module.finrank ℚ (squareMiddleHodgeClasses A) ≤ 4 := by
  let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let D := squareMiddleHodgeClasses A
  let G : FourfoldMatrix K := gramMatrix
  let U := (middleExteriorTensor K A C b₀).comp (D.subtype.baseChange K)
  let F := (MixedDivisorSquare.exteriorPairMatrix b).comp U
  let op := (LinearMap.mulRight K G).comp F
  obtain ⟨r, hr⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  have hr' : Function.LeftInverse (r.baseChange K) (D.subtype.baseChange K) := by
    intro x
    have he : (r.baseChange K).comp (D.subtype.baseChange K) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
    exact LinearMap.congr_fun he x
  have hU : Function.Injective U := by
    intro x y h
    apply hr'.injective
    have h' := congrArg (exteriorTensorToMiddle K A C b₀) h
    simp only [U, LinearMap.comp_apply] at h'
    rwa [exteriorTensorToMiddle_middleExteriorTensor K A C b₀ (middleSubtype_baseChange_mem_range K A x),
      exteriorTensorToMiddle_middleExteriorTensor K A C b₀ (middleSubtype_baseChange_mem_range K A y)] at h'
  have hf : Function.Injective F := (MixedDivisorSquare.exteriorPairMatrix_injective b).comp hU
  have hG : G * G = 1 := gramMatrix_fourfold_sq
  have hinj : Function.Injective op := by
    intro x y h
    apply hf
    have h' := congrArg (· * G) h
    simpa only [op, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, hG, mul_one] using h'
  have hsupp (x) : exteriorProjector * op x = op x := by
    change exteriorProjector * (F x * G) = F x * G
    rw [← mul_assoc, show exteriorProjector * F x = F x from MixedDivisorSquare.exteriorPairMatrix_supported b (U x)]
  have hcomm (x) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (hM : ∀ i, (M i).det = 1) :
      Commute (op x) (tensorPower (I := Fin 2) M) := by
    obtain ⟨S, hS, hG'⟩ := hgroup M hM
    let Q := tensorPower (I := Fin 2) M
    have hw := middleSplitAction_fixed K k A C C₄ h₁ h₂ j₁ j₂ b₀ b M S hS hG' x
    have hB := MixedDivisorSquare.exteriorPairMatrix_covariant b M (U x)
    dsimp only at hw hB
    change TensorProduct.map _ _ (U x) = U x at hw
    rw [hw] at hB
    change F x = Q * F x * Q.transpose at hB
    change (F x * G) * Q = Q * (F x * G)
    calc
      _ = (Q * F x * Q.transpose) * G * Q := by rw [← hB]
      _ = Q * F x * (Q.transpose * G * Q) := by noncomm_ring
      _ = _ := by rw [show Q.transpose * G * Q = G from gramMatrix_preservation M hM, mul_assoc]
  rw [← Module.finrank_baseChange (R := K) (S := ℚ) (M' := D)]
  exact finrank_le_four_of_split_exterior_comparison op hinj hcomm hsupp

#print axioms squareMiddle_hodge_finrank_le_four

end

end Mumford.MumfordSquare
