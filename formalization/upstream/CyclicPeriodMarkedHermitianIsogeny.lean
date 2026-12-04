import MumfordUpstream.CyclicPeriodPrimitiveCupPolarization
import MumfordUpstream.CyclicPeriodPrimitiveIntervalGram
import MumfordUpstream.WeightOneCharacterPeriod

/-! A rational Hermitian comparison that matches the marked period line
gives an actual algebraic isogeny comparison with the compact primitive factor. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Mumford Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CMAbelianVariety.CM
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := compactPeriodVariety b p hp
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev H := compactPeriodPrimitiveHodgeStructure b p hp ζ hζ
private abbrev J := compactPrimitiveBettiInclusion b p hp ζ hζ
private abbrev D := compactPeriodPrimitiveDeck b p hp ζ hζ

theorem compactPrimitiveDeck_character_iff (x : Complexification (P b p hp ζ hζ).range) (c : ℂ) :
    x ∈ weightOneCharacter (D b p hp ζ hζ) c ↔
      J b p hp ζ hζ x ∈ compactPeriodDeckEigenspace b p hp ζ hζ c := by
  let J := J b p hp ζ hζ
  let S := (compactPeriodBettiH1Deck b p hp ζ hζ).hom.hom
  let D := D b p hp ζ hζ
  rw [mem_weightOneCharacter]
  change (D.baseChange ℂ x = c • x) ↔ S (J x) - c • J x = 0
  rw [sub_eq_zero, ← compactPrimitiveBettiInclusion_deck b p hp ζ hζ x, ← map_smul J]
  exact (compactPrimitiveBettiInclusion_injective b p hp ζ hζ).eq_iff.symm

theorem compactPrimitiveDeck_character_split (hpRoot : IsPrimitiveRoot ζ b.coverDegree) :
    weightOneCharacter (D b p hp ζ hζ) ζ ⊔ weightOneCharacter (D b p hp ζ hζ) ζ⁻¹ = ⊤ := by
  let J := J b p hp ζ hζ
  let E₁ := compactPeriodDeckEigenspace b p hp ζ hζ ζ
  let E₂ := compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹
  have hR : J.range = E₁ ⊔ E₂ := compactPrimitiveBettiInclusion_range b p hp ζ hζ hpRoot
  apply le_antisymm le_top
  intro x _
  have hx : J x ∈ E₁ ⊔ E₂ := hR ▸ ⟨x,rfl⟩
  obtain ⟨u,hu,v,hv,hSum⟩ := Submodule.mem_sup.mp hx
  have huR : u ∈ J.range := hR.symm ▸ Submodule.mem_sup_left hu
  have hvR : v ∈ J.range := hR.symm ▸ Submodule.mem_sup_right hv
  obtain ⟨a,ha⟩ := huR
  obtain ⟨c,hc⟩ := hvR
  have haE : a ∈ weightOneCharacter (D b p hp ζ hζ) ζ :=
    (compactPrimitiveDeck_character_iff b p hp ζ hζ a ζ).mpr (ha.symm ▸ hu)
  have hcE : c ∈ weightOneCharacter (D b p hp ζ hζ) ζ⁻¹ :=
    (compactPrimitiveDeck_character_iff b p hp ζ hζ c ζ⁻¹).mpr (hc.symm ▸ hv)
  refine Submodule.mem_sup.mpr ⟨a,haE,c,hcE,(compactPrimitiveBettiInclusion_injective b p hp ζ hζ) ?_⟩
  rw [map_add,ha,hc,hSum]

/-- The marked line in the actual holomorphic Betti character of the compact curve. -/
def compactPrimitiveMarkedHolomorphicLine : Submodule ℂ (Complexification (P b p hp ζ hζ).range) :=
  ((V b p hp).pureBettiSubspace 1 0 ⊓ compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹).comap (J b p hp ζ hζ)

theorem compactPrimitiveMarkedHolomorphicLine_eq :
    compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ =
      (H b p hp ζ hζ).holomorphic ⊓ weightOneCharacter (D b p hp ζ hζ) ζ⁻¹ := by
  ext x
  change (J b p hp ζ hζ x ∈ (V b p hp).pureBettiSubspace 1 0 ∧
    J b p hp ζ hζ x ∈ compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹) ↔
      (J b p hp ζ hζ x ∈ (V b p hp).pureBettiSubspace 1 0 ∧
        x ∈ weightOneCharacter (D b p hp ζ hζ) ζ⁻¹)
  rw [compactPrimitiveDeck_character_iff]

private theorem complex_pairing_map_of_rational_scale {U W : Type} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup W] [Module ℚ W] (e : U ≃ₗ[ℚ] W) (B : LinearMap.BilinForm ℚ U)
    (C : LinearMap.BilinForm ℚ W) (c : ℚ) (h : ∀ x y, C (e x) (e y) = c * B x y)
    (x y : Complexification U) :
    let f := e.toLinearMap.baseChange ℂ
    C.baseChange ℂ (f x) (f y) = (c : ℂ) * B.baseChange ℂ x y := by
  let f := e.toLinearMap.baseChange ℂ
  change C.baseChange ℂ (f x) (f y) = (c : ℂ) * B.baseChange ℂ x y
  induction x using TensorProduct.inductionOn with
  | add a d ha hd => simp only [map_add, LinearMap.add_apply, ha, hd, mul_add]
  | tmul z x =>
    induction y using TensorProduct.inductionOn with
    | add a d ha hd => simp only [map_add, ha, hd, mul_add]
    | tmul w y =>
      simp [f, LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h, Algebra.smul_def]
      ring

variable {U : Type} [AddCommGroup U] [Module ℚ U] [Module (PrimitiveDeckField b) U]
variable [IsScalarTower ℚ (PrimitiveDeckField b) U]

private abbrev T := scalarEndomorphism (PrimitiveDeckField b) (primitiveDeckRoot b) (U := U)

/-- A marked rational Hermitian similarity intertwining the inverse
primitive holomorphic period gives the full rational Hodge equivalence. -/
theorem compactPrimitiveHodgeEquiv_of_markedHermitian (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (A : WeightOneHodgeStructure U) (B : CM.Polarization.WeightOnePolarization A)
    (hT : IsHodgeMap A A (T b (U := U)))
    (hAux : U → U → PrimitiveDeckField b) (a c : ℚ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hTrace : ∀ x y, B.form x y = a * Algebra.trace ℚ (PrimitiveDeckField b)
      (hAux x y / (2 * primitiveDeckImaginary b)))
    (e : U ≃ₗ[PrimitiveDeckField b] (P b p hp ζ hζ).range)
    (hIsom : ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (e x) (e y) =
      algebraMap ℚ (PrimitiveDeckField b) c * hAux x y)
    (hL : (A.holomorphic ⊓ weightOneCharacter (T b (U := U)) ζ⁻¹).map
      ((e.restrictScalars ℚ).toLinearMap.baseChange ℂ) = compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ) :
    ∀ x, (e.restrictScalars ℚ).toLinearMap.baseChange ℂ x ∈ (H b p hp ζ hζ).holomorphic ↔ x ∈ A.holomorphic := by
  let eQ := e.restrictScalars ℚ
  let f := eQ.baseChange ℚ ℂ _ _
  let D := D b p hp ζ hζ
  let T := T b (U := U)
  have hInt : eQ.toLinearMap.comp T = D.comp eQ.toLinearMap := by
    apply LinearMap.ext
    intro x
    change e (primitiveDeckRoot b • x) = D (e x)
    rw [map_smul, compactPrimitiveDeck_smul, compactPeriodPrimitiveDeckFieldAction_root]
  have hF (x : Complexification U) : f (T.baseChange ℂ x) = D.baseChange ℂ (f x) := by
    have h := congrArg (LinearMap.baseChange ℂ) hInt
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
    exact DFunLike.congr_fun h x
  have hχ (d : ℂ) (x : Complexification U) : f x ∈ weightOneCharacter D d ↔ x ∈ weightOneCharacter T d := by
    simp only [mem_weightOneCharacter, ← hF, ← map_smul]
    exact f.injective.eq_iff
  have hSplitNative := compactPrimitiveDeck_character_split b p hp ζ hζ hRoot
  have hs : weightOneCharacter T ζ ⊔ weightOneCharacter T ζ⁻¹ = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hx : f x ∈ weightOneCharacter D ζ ⊔ weightOneCharacter D ζ⁻¹ := hSplitNative ▸ Submodule.mem_top
    obtain ⟨y,hy,z,hz,hxSum⟩ := Submodule.mem_sup.mp hx
    have hy' : f.symm y ∈ weightOneCharacter T ζ := (hχ ζ _).mp (by simpa only [f.apply_symm_apply] using hy)
    have hz' : f.symm z ∈ weightOneCharacter T ζ⁻¹ := (hχ ζ⁻¹ _).mp (by simpa only [f.apply_symm_apply] using hz)
    refine Submodule.mem_sup.mpr ⟨f.symm y,hy',f.symm z,hz',f.injective ?_⟩
    rw [map_add,f.apply_symm_apply,f.apply_symm_apply,hxSum]
  have hstar : star ζ = ζ⁻¹ := (Complex.inv_eq_conj (hRoot.norm'_eq_one b.coverDegree_ne_zero)).symm
  have hstarInv : star (ζ⁻¹) = ζ := by rw [← hstar, star_star]
  have hne : ζ⁻¹ ≠ star (ζ⁻¹) := by
    rw [hstarInv]
    intro h
    have hPow : ζ ^ 2 = 1 := calc
      ζ ^ 2 = ζ⁻¹ * ζ := (pow_two ζ).trans (congrArg (· * ζ) h.symm)
      _ = 1 := inv_mul_cancel₀ (hRoot.ne_zero b.coverDegree_ne_zero)
    exact hRoot.pow_ne_one_of_pos_of_lt (by decide) (by cases b <;> decide) hPow
  have hSplit : weightOneCharacter T ζ⁻¹ ⊔ weightOneCharacter T (star (ζ⁻¹)) = ⊤ := by
    rw [hstarInv, sup_comm]
    exact hs
  obtain ⟨ε,hε,Q,hQ⟩ := exists_orientedCompactPrimitiveCupPolarization b p hp ζ hζ
  have hε₀ : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hpPair (x y : U) : Q.form (e x) (e y) = (ε * c / a) * B.form x y := by
    rw [hQ, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← compactPrimitiveHermitian_trace,
      hIsom, mul_div_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul, hTrace]
    field_simp
  have hPair (x y : Complexification U) : Q.form.baseChange ℂ (f x) (f y) =
      ((ε * c / a : ℚ) : ℂ) * B.form.baseChange ℂ x y :=
    complex_pairing_map_of_rational_scale eQ B.form Q.form (ε * c / a) hpPair x y
  have hL' : (A.holomorphic ⊓ weightOneCharacter T ζ⁻¹).map f.toLinearMap =
      (H b p hp ζ hζ).holomorphic ⊓ weightOneCharacter D ζ⁻¹ := by
    exact hL.trans (compactPrimitiveMarkedHolomorphicLine_eq b p hp ζ hζ)
  exact weightOneHodgeEquiv_of_character_period A (H b p hp ζ hζ) T D hT
    (compactPeriodPrimitiveDeck_isHodgeMap b p hp ζ hζ) B Q ζ⁻¹ hne hSplit f hF hL'
    ((ε * c / a : ℚ) : ℂ) (Rat.cast_ne_zero.mpr (div_ne_zero (mul_ne_zero hε₀ hc) ha)) hPair

/-- The marked comparison is implemented by actual algebraic group maps
between the auxiliary realization and the primitive factor. -/
theorem compactPrimitiveIsogeny_of_markedHermitian (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (A : WeightOneHodgeStructure U) (B : CM.Polarization.WeightOnePolarization A)
    (Areal : CMKnownResults.CM.HodgeRealization A) (Creal : CMKnownResults.CM.HodgeRealization (H b p hp ζ hζ))
    (hT : IsHodgeMap A A (T b (U := U)))
    (hAux : U → U → PrimitiveDeckField b) (a c : ℚ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hTrace : ∀ x y, B.form x y = a * Algebra.trace ℚ (PrimitiveDeckField b)
      (hAux x y / (2 * primitiveDeckImaginary b)))
    (e : U ≃ₗ[PrimitiveDeckField b] (P b p hp ζ hζ).range)
    (hIsom : ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (e x) (e y) =
      algebraMap ℚ (PrimitiveDeckField b) c * hAux x y)
    (hL : (A.holomorphic ⊓ weightOneCharacter (T b (U := U)) ζ⁻¹).map
      ((e.restrictScalars ℚ).toLinearMap.baseChange ℂ) = compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ) :
    ∃ (f : Creal.abelianVariety.toOver ⟶ Areal.abelianVariety.toOver)
      (g : Areal.abelianVariety.toOver ⟶ Creal.abelianVariety.toOver) (m n : ℕ),
      0 < m ∧ 0 < n ∧ IsMonHom f ∧ IsMonHom g ∧
      f ≫ g = (𝟙 Creal.abelianVariety.toOver) ^ (m * n) ∧
      g ≫ f = (𝟙 Areal.abelianVariety.toOver) ^ (m * n) ∧
      (∀ x, ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (Areal.comparison x) = Creal.comparison (e x)) ∧
      (∀ y, ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) (Creal.comparison y) = Areal.comparison (e.symm y)) ∧
      ∀ (t : PrimitiveDeckField b) (x : U), ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (Areal.comparison (t • x)) =
        Creal.comparison (t • e x) :=
  realized_weightOneFieldHodgeEquiv_isogeny A (H b p hp ζ hζ) Areal Creal e
    (compactPrimitiveHodgeEquiv_of_markedHermitian b p hp ζ hζ hRoot A B hT hAux a c ha hc hTrace e hIsom hL)

#print axioms compactPrimitiveHodgeEquiv_of_markedHermitian
#print axioms compactPrimitiveIsogeny_of_markedHermitian

end

end MumfordUpstream.CyclicPeriodCompactCurve
