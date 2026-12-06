import MumfordUpstream.CurveRetraction
import MumfordUpstream.WeightOneSplit
import MumfordUpstream.WeightOneFaithfulness
import MumfordUpstream.AlbaneseH1Product

/-! Assemble the polynomial section and weight-one realization into an
actual split abelian factor up to isogeny. -/

namespace Mumford.Betti

open CategoryTheory MonoidalCategory
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open WeightOne.CM
open Mumford.AbelianProducts (finiteProduct)
open scoped CategoryTheory.MonObj

noncomputable section

variable {I : Type} [Fintype I] {C : I → Variety} {X : Variety}

/-- If the actual curve actions generate the specified weight-one summand,
the polynomial section gives the subgroup factor of the abelian source
up to isogeny. The two group morphisms realize the prescribed Betti maps. -/
theorem polarizedCurveCorrespondences_algebraicSplit
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (W : Submodule ℚ (X.rationalCohomology 5)) (hW : ∀ a, sumForward Z a ∈ W)
    (hgen : Function.Surjective ((sumForward Z).codRestrict W hW))
    (H : WeightOneHodgeStructure W) (K : WeightOneHodgeStructure (CurveCohomology C))
    (PW : CM.Polarization.WeightOnePolarization H) (PU : CM.Polarization.WeightOnePolarization K)
    (hPW : PW.form = (pairingLinear X 5 5 (by simp [hX])).compl₁₂ W.subtype W.subtype)
    (hPU : PU.form = curvePairing Z)
    (hΓ : IsHodgeMap K H ((sumForward Z).codRestrict W hW))
    (A : AbelianVariety) (e : A.variety.rationalCohomology 1 ≃ₗ[ℚ] CurveCohomology C)
    (he10 : ∀ x, x ∈ A.h1Holomorphic ↔ e.toLinearMap.baseChange ℂ x ∈ K.holomorphic)
    (he01 : ∀ x, x ∈ A.h1Antiholomorphic ↔ e.toLinearMap.baseChange ℂ x ∈ K.antiholomorphic) :
    let Γ := (sumForward Z).codRestrict W hW
    let Δ := (sumTranspose Z).comp W.subtype
    ∃ (P : Polynomial ℚ) (B : CMKnownResults.CM.HodgeRealization H)
      (f : A.toOver ⟶ B.abelianVariety.toOver) (g : B.abelianVariety.toOver ⟶ A.toOver)
      (m n : ℕ), 0 < m ∧ 0 < n ∧ IsMonHom f ∧ IsMonHom g ∧
        g ≫ f = (𝟙 B.abelianVariety.toOver) ^ (m * n) ∧
        (((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f).comp B.comparison.toLinearMap =
          e.symm.toLinearMap.comp (Δ.comp (Polynomial.aeval (Γ.comp Δ) P))) ∧
        (B.comparison.symm.toLinearMap.comp ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) = Γ.comp e.toLinearMap) := by
  let Γ := (sumForward Z).codRestrict W hW
  let Δ := (sumTranspose Z).comp W.subtype
  obtain ⟨P, hP, hPtype⟩ := polarizedCurveCorrespondences_polynomialSection
    Z hX W hW hgen H K PW PU hPW hPU hΓ
  let t := Δ.comp (Polynomial.aeval (Γ.comp Δ) P)
  have hsplit : (Γ.comp e.toLinearMap).comp (e.symm.toLinearMap.comp t) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change Γ (e (e.symm (t x))) = x
    rw [e.apply_symm_apply]
    exact DFunLike.congr_fun hP x
  have hInv (x : Complexification (CurveCohomology C)) :
      e.toLinearMap.baseChange ℂ (e.symm.toLinearMap.baseChange ℂ x) = x := by
    have h := congrArg (LinearMap.baseChange ℂ) e.comp_symm
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact DFunLike.congr_fun h x
  have hi10 (x) (hx : x ∈ H.holomorphic) :
      (e.symm.toLinearMap.comp t).baseChange ℂ x ∈ A.h1Holomorphic := by
    apply (he10 _).mpr
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hInv]
    exact hPtype x hx
  have hi01 (x) (hx : x ∈ H.antiholomorphic) :
      (e.symm.toLinearMap.comp t).baseChange ℂ x ∈ A.h1Antiholomorphic := by
    apply (he01 _).mpr
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hInv]
    exact hPtype.map_antiholomorphic hx
  have hr10 (x) (hx : x ∈ A.h1Holomorphic) :
      (Γ.comp e.toLinearMap).baseChange ℂ x ∈ H.holomorphic := by
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact hΓ _ ((he10 x).mp hx)
  have hr01 (x) (hx : x ∈ A.h1Antiholomorphic) :
      (Γ.comp e.toLinearMap).baseChange ℂ x ∈ H.antiholomorphic := by
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact hΓ.map_antiholomorphic ((he01 x).mp hx)
  obtain ⟨B, f, g, m, n, hm, hn, hf, hg, hi, hr, hinv⟩ := splitWeightOneRealization A H PW
    (e.symm.toLinearMap.comp t) (Γ.comp e.toLinearMap) hsplit hi10 hi01 hr10 hr01
  let _ := hf
  let _ := hg
  exact ⟨P, B, f, g, m, n, hm, hn, hf, hg, h1Pullback_retraction f g hm hn hinv, hi, hr⟩

set_option maxRecDepth 4096 in
/-- For a genuine family of pointed source curves, the abelian source
and its Betti comparison are supplied by the product of their Albanese
varieties. The source Hodge structure has the componentwise types. -/
theorem polarizedCurveCorrespondences_split_from_albaneseProduct
    {k : ℕ} {C : Fin (k + 1) → Variety} {X : Variety}
    (c : ∀ i, 𝟙_ (Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase) ⟶ (C i).toOver)
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (W : Submodule ℚ (X.rationalCohomology 5)) (hW : ∀ a, sumForward Z a ∈ W)
    (hgen : Function.Surjective ((sumForward Z).codRestrict W hW))
    (H : WeightOneHodgeStructure W) (K : WeightOneHodgeStructure (CurveCohomology C))
    (Kᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction.IsCanonicalH1 (C i) (Kᵢ i))
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      (x ∈ K.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).holomorphic) ∧
      (x ∈ K.antiholomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).antiholomorphic))
    (PW : CM.Polarization.WeightOnePolarization H) (PU : CM.Polarization.WeightOnePolarization K)
    (hPW : PW.form = (pairingLinear X 5 5 (by simp [hX])).compl₁₂ W.subtype W.subtype)
    (hPU : PU.form = curvePairing Z)
    (hΓ : IsHodgeMap K H ((sumForward Z).codRestrict W hW)) :
    let Γ := (sumForward Z).codRestrict W hW
    let Δ := (sumTranspose Z).comp W.subtype
    ∃ (A : Fin (k + 1) → AbelianVariety)
      (e : (finiteProduct k A).variety.rationalCohomology 1 ≃ₗ[ℚ] CurveCohomology C)
      (P : Polynomial ℚ) (B : CMKnownResults.CM.HodgeRealization H)
      (f : (finiteProduct k A).toOver ⟶ B.abelianVariety.toOver)
      (g : B.abelianVariety.toOver ⟶ (finiteProduct k A).toOver) (m n : ℕ),
      0 < m ∧ 0 < n ∧ IsMonHom f ∧ IsMonHom g ∧ g ≫ f = (𝟙 B.abelianVariety.toOver) ^ (m * n) ∧
        (((m : ℚ)⁻¹ • AbelianVariety.h1Pullback f).comp B.comparison.toLinearMap =
          e.symm.toLinearMap.comp (Δ.comp (Polynomial.aeval (Γ.comp Δ) P))) ∧
        (B.comparison.symm.toLinearMap.comp ((n : ℚ)⁻¹ • AbelianVariety.h1Pullback g) = Γ.comp e.toLinearMap) := by
  obtain ⟨A, _, J, e, hJ, _, he⟩ := Mumford.AlbaneseH1Product.albaneseProduct_h1_realization k C c
  have hhol (i : Fin (k + 1)) : (J i).holomorphic = (Kᵢ i).holomorphic :=
    (hJ i).2.1.trans (hcanonical i).1.symm
  have hanti (i : Fin (k + 1)) : (J i).antiholomorphic = (Kᵢ i).antiholomorphic :=
    (hJ i).2.2.trans (hcanonical i).2.symm
  have he10 (x : Complexification ((finiteProduct k A).variety.rationalCohomology 1)) :
      x ∈ (finiteProduct k A).h1Holomorphic ↔ e.toLinearMap.baseChange ℂ x ∈ K.holomorphic := by
    rw [(he x).1, (hTypes (e.toLinearMap.baseChange ℂ x)).1]
    simp only [hhol, LinearMap.baseChange_comp, LinearMap.comp_apply]
  have he01 (x : Complexification ((finiteProduct k A).variety.rationalCohomology 1)) :
      x ∈ (finiteProduct k A).h1Antiholomorphic ↔ e.toLinearMap.baseChange ℂ x ∈ K.antiholomorphic := by
    rw [(he x).2, (hTypes (e.toLinearMap.baseChange ℂ x)).2]
    simp only [hanti, LinearMap.baseChange_comp, LinearMap.comp_apply]
  obtain ⟨P, B, f, g, m, n, h⟩ := polarizedCurveCorrespondences_algebraicSplit
    Z hX W hW hgen H K PW PU hPW hPU hΓ (finiteProduct k A) e he10 he01
  exact ⟨A, e, P, B, f, g, m, n, h⟩

#print axioms polarizedCurveCorrespondences_algebraicSplit
#print axioms polarizedCurveCorrespondences_split_from_albaneseProduct

end

end Mumford.Betti
