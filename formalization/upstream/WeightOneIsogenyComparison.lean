import MumfordUpstream.QuaternionWeightOneCorrespondences
import MumfordUpstream.WeightOneFaithfulness

/-! A rational Hodge equivalence between two realized weight-one spaces
gives algebraic maps whose composites are actual multiplication maps. -/

namespace Mumford

open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.Intrinsic
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CMAbelianVariety.CM
open scoped CategoryTheory.MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem baseChange_equiv_inv {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (e : U ≃ₗ[ℚ] V) (v : Complexification V) :
    e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ v) = v := by
  have h := congrArg (LinearMap.baseChange ℂ) e.comp_symm
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
  exact DFunLike.congr_fun h v

private theorem comp_eq_mul_of_inverse_h1 {A B : AbelianVariety}
    (f : A.toOver ⟶ B.toOver) (g : B.toOver ⟶ A.toOver) [IsMonHom f] [IsMonHom g]
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f).comp
      ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) = LinearMap.id) :
    f ≫ g = (𝟙 A.toOver) ^ (m * n) := by
  let : IsMonHom ((𝟙 A.toOver) ^ (m * n)) :=
    MultiplicationPeriods.IntrinsicLinearMaps.nativePow_isMonHom (𝟙 A.toOver) (m * n)
  apply h1Pullback_faithful
  rw [h1Pullback_comp, h1Pullback_pointwisePow, h1Pullback_id]
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun h x
  change (m : ℚ)⁻¹ • AbelianVariety.h1Pullback f
    ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g x) = x at hx
  rw [map_smul, smul_smul] at hx
  have hm₀ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn₀ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc : ((m : ℚ) * (n : ℚ)) * ((m : ℚ)⁻¹ * (n : ℚ)⁻¹) = 1 := by field_simp
  simpa only [Nat.cast_mul, smul_smul, hc, one_smul, LinearMap.comp_apply,
    ← Nat.cast_smul_eq_nsmul ℚ, LinearMap.smul_apply, LinearMap.id_apply] using
    congrArg (fun y : A.variety.rationalCohomology 1 => ((m * n : ℕ) : ℚ) • y) hx

/-- An equivalence matching the holomorphic spaces yields an actual
comparison up to isogeny of the given algebraic realizations. -/
theorem realized_weightOneHodgeEquiv_isogeny {U V : Type} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (H : WeightOneHodgeStructure U) (J : WeightOneHodgeStructure V)
    (A : CMKnownResults.CM.HodgeRealization H) (B : CMKnownResults.CM.HodgeRealization J) (e : U ≃ₗ[ℚ] V)
    (hH : ∀ x, e.toLinearMap.baseChange ℂ x ∈ J.holomorphic ↔ x ∈ H.holomorphic) :
    let E := (A.comparison.symm.trans e).trans B.comparison
    ∃ (f : B.abelianVariety.toOver ⟶ A.abelianVariety.toOver)
      (g : A.abelianVariety.toOver ⟶ B.abelianVariety.toOver) (m n : ℕ),
      0 < m ∧ 0 < n ∧ IsMonHom f ∧ IsMonHom g ∧
      ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f = E.toLinearMap) ∧
      ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g = E.symm.toLinearMap) ∧
      f ≫ g = (𝟙 B.abelianVariety.toOver) ^ (m * n) ∧
      g ≫ f = (𝟙 A.abelianVariety.toOver) ^ (m * n) := by
  let E := (A.comparison.symm.trans e).trans B.comparison
  have hfwd : IsHodgeMap H J e.toLinearMap := fun x hx => (hH x).mpr hx
  have hrev : IsHodgeMap J H e.symm.toLinearMap := by
    intro x hx
    apply (hH _).mp
    rwa [baseChange_equiv_inv]
  have hA (x) : e.toLinearMap.baseChange ℂ x ∈ J.antiholomorphic ↔ x ∈ H.antiholomorphic := by
    constructor
    · intro hx
      have h := hrev.map_antiholomorphic hx
      have he : e.symm.toLinearMap.baseChange ℂ (e.toLinearMap.baseChange ℂ x) = x := by
        simpa only [LinearEquiv.symm_symm] using baseChange_equiv_inv e.symm x
      rwa [he] at h
    · exact hfwd.map_antiholomorphic
  have hE (x : Complexification (A.abelianVariety.variety.rationalCohomology 1)) :
      E.toLinearMap.baseChange ℂ x = B.comparison.toLinearMap.baseChange ℂ
        (e.toLinearMap.baseChange ℂ (A.comparison.symm.toLinearMap.baseChange ℂ x)) := by
    change (B.comparison.toLinearMap.comp (e.toLinearMap.comp A.comparison.symm.toLinearMap)).baseChange ℂ x = _
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have ho (x) : E.toLinearMap.baseChange ℂ x ∈ B.abelianVariety.h1Holomorphic ↔ x ∈ A.abelianVariety.h1Holomorphic := by
    rw [hE, B.holomorphic, hH, ← A.holomorphic, baseChange_equiv_inv]
  have ha (x) : E.toLinearMap.baseChange ℂ x ∈ B.abelianVariety.h1Antiholomorphic ↔ x ∈ A.abelianVariety.h1Antiholomorphic := by
    rw [hE, B.antiholomorphic, hA, ← A.antiholomorphic, baseChange_equiv_inv]
  obtain ⟨f,g,m,n,hm,hn,hf,hg,hfn,hgn,hfg,hgf⟩ :=
    algebraic_weight_one_equivalence A.abelianVariety B.abelianVariety E ho ha
  let _ := hf
  let _ := hg
  exact ⟨f,g,m,n,hm,hn,hf,hg,hfn,hgn,comp_eq_mul_of_inverse_h1 f g m n hm hn hgf,
    (comp_eq_mul_of_inverse_h1 g f n m hn hm hfg).trans (by rw [Nat.mul_comm])⟩

/-- If the period comparison is `K`-linear, its algebraic pullback after
clearing denominators implements the same scalar action on actual Betti groups. -/
theorem realized_weightOneFieldHodgeEquiv_isogeny {K U V : Type} [Field K] [Algebra ℚ K]
    [AddCommGroup U] [Module ℚ U] [Module K U] [IsScalarTower ℚ K U]
    [AddCommGroup V] [Module ℚ V] [Module K V] [IsScalarTower ℚ K V]
    (H : WeightOneHodgeStructure U) (J : WeightOneHodgeStructure V)
    (A : CMKnownResults.CM.HodgeRealization H) (B : CMKnownResults.CM.HodgeRealization J) (e : U ≃ₗ[K] V)
    (h : ∀ x, (e.restrictScalars ℚ).toLinearMap.baseChange ℂ x ∈ J.holomorphic ↔ x ∈ H.holomorphic) :
    ∃ (f : B.abelianVariety.toOver ⟶ A.abelianVariety.toOver)
      (g : A.abelianVariety.toOver ⟶ B.abelianVariety.toOver) (m n : ℕ),
      0 < m ∧ 0 < n ∧ IsMonHom f ∧ IsMonHom g ∧
      f ≫ g = (𝟙 B.abelianVariety.toOver) ^ (m * n) ∧ g ≫ f = (𝟙 A.abelianVariety.toOver) ^ (m * n) ∧
      (∀ x, ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (A.comparison x) = B.comparison (e x)) ∧
      (∀ y, ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) (B.comparison y) = A.comparison (e.symm y)) ∧
      ∀ (a : K) (x : U), ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (A.comparison (a • x)) = B.comparison (a • e x) := by
  obtain ⟨f,g,m,n,hm,hn,hf,hg,hfn,hgn,hfg,hgf⟩ :=
    realized_weightOneHodgeEquiv_isogeny H J A B (e.restrictScalars ℚ) h
  have hfx (x) : ((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (A.comparison x) = B.comparison (e x) := by
    rw [hfn]
    change B.comparison (e (A.comparison.symm (A.comparison x))) = _
    rw [A.comparison.symm_apply_apply]
  have hgy (y) : ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) (B.comparison y) = A.comparison (e.symm y) := by
    rw [hgn]
    change A.comparison (e.symm (B.comparison.symm (B.comparison y))) = _
    rw [B.comparison.symm_apply_apply]
  refine ⟨f,g,m,n,hm,hn,hf,hg,hfg,hgf,hfx,hgy,?_⟩
  intro a x
  rw [hfx, map_smul]

#print axioms realized_weightOneHodgeEquiv_isogeny
#print axioms realized_weightOneFieldHodgeEquiv_isogeny

end

end Mumford
