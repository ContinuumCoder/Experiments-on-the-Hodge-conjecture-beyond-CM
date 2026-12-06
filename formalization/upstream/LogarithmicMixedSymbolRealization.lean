import MumfordUpstream.LogarithmicAlgebraicRealization
import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Forms
import OAI.AlgebraicGeometry.Comparison.Betti.KaehlerEquivalence
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.CochainNaturality

/-! Realization of algebraic generators with any specified logarithmic
factors, using the same normal-plane form as in the Thom comparison. -/

namespace MumfordUpstream.LogarithmicMeridian

open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

private theorem wedge_smul_selected {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {n : ℕ} (v : Fin n → (T [⋀^Fin 1]→L[ℝ] ℂ)) (s : Fin n → ℂ)
    (c : ℂ) (I : Finset (Fin n)) :
    AlternatingCovectors.Smooth.iteratedCovectorWedge n ((∏ i ∈ I, s i) * c) v =
      AlternatingCovectors.Smooth.iteratedCovectorWedge n c
        (fun i => if i ∈ I then s i • v i else v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have h : (fun j => if j ∈ insert i I then s j • v j else v j) =
        Function.update (fun j => if j ∈ I then s j • v j else v j) i (s i • v i) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [hji]
    have hvi : (if i ∈ I then s i • v i else v i) = v i := by simp [hi]
    conv_rhs => rw [h, ← hvi]
    rw [AlternatingCovectors.Smooth.iteratedCovectorWedge_smul_slot, Function.update_eq_self,
      ← ih, Finset.prod_insert hi, mul_assoc,
      AlternatingCovectors.Smooth.iteratedCovectorWedge_smul_coeff]

variable {E X A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [CommRing A] [Algebra ℂ A]

local instance tangentNormedGroup (x : X) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)

local instance tangentNormedSpace (x : X) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

private theorem logarithmicCovector (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a)) (u : Aˣ) (x : X) :
    Algebra.SmoothManifoldForm.pullback (evaluatedUnit φ u)
        (evaluatedUnit_contMDiff φ hφ u) logarithmicNormalForm x =
      φ (↑u⁻¹ : A) x • Smooth.SymbolPointwise.functionCovector φ hφ (u : A) x := by
  rw [← smoothFormMap_unitLogarithmic φ hφ u, Smooth.CochainMap.smoothFormMap_one,
    Smooth.FormRealization.oneFormMap_symbol]
  rfl

/-- In every degree, a generator containing ordinary factors and
any finite set of logarithmic factors realizes to the genuine
ordered exterior product of ordinary derivatives and pulls of dw/w. -/
theorem smoothFormMap_mixedLogarithmicSymbol (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (n : ℕ) (I : Finset (Fin n)) (a : Fin n → A) (u : Fin n → Aˣ)
    (ha : ∀ i ∈ I, a i = (u i : A)) (c : A) (x : X) :
    Smooth.CochainMap.smoothFormMap φ hφ n
        (Algebraic.Forms.formSymbol A (Fin.cons ((∏ i ∈ I, (↑(u i)⁻¹ : A)) * c) a)) x =
      AlternatingCovectors.Smooth.iteratedCovectorWedge n (φ c x) (fun i =>
        if i ∈ I then Algebra.SmoothManifoldForm.pullback (evaluatedUnit φ (u i))
          (evaluatedUnit_contMDiff φ hφ (u i)) logarithmicNormalForm x
        else Smooth.SymbolPointwise.functionCovector φ hφ (a i) x) := by
  classical
  rw [Smooth.CochainMap.smoothFormMap_symbol, Smooth.SymbolPointwise.smoothSymbol_covectors]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hCoefficient : φ ((∏ i ∈ I, (↑(u i)⁻¹ : A)) * c) x =
      (∏ i ∈ I, φ (↑(u i)⁻¹ : A) x) * φ c x := by
    rw [map_mul, ContinuousMap.mul_apply, map_prod, ContinuousMap.prod_apply]
  rw [hCoefficient, wedge_smul_selected]
  congr 1
  funext i
  by_cases hi : i ∈ I
  · simp only [hi, ite_true, ha i hi]
    exact (logarithmicCovector φ hφ (u i) x).symm
  · simp [hi]

#print axioms smoothFormMap_mixedLogarithmicSymbol

private theorem exterior_smul_selected {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    {n : ℕ} (v : Fin n → T) (s : Fin n → R) (I : Finset (Fin n)) :
    (∏ i ∈ I, s i) • exteriorPower.ιMulti R n v =
      exteriorPower.ιMulti R n (fun i => if i ∈ I then s i • v i else v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let w := fun j => if j ∈ I then s j • v j else v j
    have h : (fun j => if j ∈ insert i I then s j • v j else v j) =
        Function.update w i (s i • w i) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [w, hi]
      · simp [w, hji]
    rw [h, AlternatingMap.map_update_smul, Function.update_eq_self]
    change _ = s i • exteriorPower.ιMulti R n (fun j => if j ∈ I then s j • v j else v j)
    rw [← ih, Finset.prod_insert hi, mul_smul]

/-- The underlying Kähler exterior word used by the logarithmic
Newton chart bases. A logged factor is the corresponding regular
derivative multiplied by its unit inverse. -/
def mixedKaehlerExteriorSymbol (n : ℕ) (I : Finset (Fin n))
    (a : Fin n → A) (u : Fin n → Aˣ) (c : A) : ⋀[A]^n Ω[A⁄ℂ] :=
  c • exteriorPower.ιMulti A n (fun i =>
    if i ∈ I then (↑(u i)⁻¹ : A) • KaehlerDifferential.D ℂ A (a i)
    else KaehlerDifferential.D ℂ A (a i))

theorem exteriorFormsEquiv_mixedLogarithmicSymbol (n : ℕ) (I : Finset (Fin n))
    (a : Fin n → A) (u : Fin n → Aˣ) (c : A) :
    Exterior.Forms.exteriorFormsEquiv A n
      (Algebraic.Forms.formSymbol A (Fin.cons ((∏ i ∈ I, (↑(u i)⁻¹ : A)) * c) a)) =
    mixedKaehlerExteriorSymbol n I a u c := by
  rw [Exterior.Forms.exteriorFormsEquiv_symbol]
  simp only [Fin.cons_zero, Fin.cons_succ, mixedKaehlerExteriorSymbol]
  rw [mul_comm, mul_smul, exterior_smul_selected]

/-- The native Kähler exterior word has the same genuine realization
in the ordinary-to-supported comparison. -/
theorem smoothFormMap_mixedKaehlerExteriorSymbol (φ : A →ₐ[ℂ] C(X,ℂ))
    (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (n : ℕ) (I : Finset (Fin n)) (a : Fin n → A) (u : Fin n → Aˣ)
    (ha : ∀ i ∈ I, a i = (u i : A)) (c : A) (x : X) :
    Smooth.CochainMap.smoothFormMap φ hφ n
        ((Exterior.Forms.exteriorFormsEquiv A n).symm (mixedKaehlerExteriorSymbol n I a u c)) x =
      AlternatingCovectors.Smooth.iteratedCovectorWedge n (φ c x) (fun i =>
        if i ∈ I then Algebra.SmoothManifoldForm.pullback (evaluatedUnit φ (u i))
          (evaluatedUnit_contMDiff φ hφ (u i)) logarithmicNormalForm x
        else Smooth.SymbolPointwise.functionCovector φ hφ (a i) x) := by
  rw [← exteriorFormsEquiv_mixedLogarithmicSymbol, LinearEquiv.symm_apply_apply]
  exact smoothFormMap_mixedLogarithmicSymbol φ hφ n I a u ha c x

#print axioms exteriorFormsEquiv_mixedLogarithmicSymbol
#print axioms smoothFormMap_mixedKaehlerExteriorSymbol

/-- Multiplying a local defining function by an invertible transition
factor adds the regular logarithmic differential of that factor. -/
theorem algebraicUnitLogarithmic_mul (u v : Aˣ) :
    Algebraic.Forms.formSymbol A ![(↑(u * v)⁻¹ : A),(↑(u * v) : A)] =
      Algebraic.Forms.formSymbol A ![(↑u⁻¹ : A),(u : A)] +
      Algebraic.Forms.formSymbol A ![(↑v⁻¹ : A),(v : A)] := by
  have hu : (↑(u * v)⁻¹ : A) * (u : A) = (↑v⁻¹ : A) := by
    rw [← Units.val_mul]
    congr 1
    group
  have hv : (↑(u * v)⁻¹ : A) * (v : A) = (↑u⁻¹ : A) := by
    rw [mul_comm u v, ← Units.val_mul]
    congr 1
    group
  change KaehlerEquivalence.oneSymbol A (↑(u*v)⁻¹ : A) ((u : A) * (v : A)) =
    KaehlerEquivalence.oneSymbol A (↑u⁻¹ : A) (u : A) +
      KaehlerEquivalence.oneSymbol A (↑v⁻¹ : A) (v : A)
  rw [KaehlerEquivalence.oneSymbol_mul_diff, hu, hv, add_comm]

/-- Realization of native exterior Kähler forms commutes with an
overlap map once evaluation of ordinary functions commutes. This
uses the actual exterior pullback and the actual smooth pullback. -/
theorem smoothFormMap_kaehlerExterior_naturality
    {F Y B : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] C(X,ℂ)) (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))
    (ψ : B →ₐ[ℂ] C(Y,ℂ)) (hψ : ∀ b : B, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℂ) ∞ (ψ b))
    (r : B →ₐ[ℂ] A) (f : X → Y) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hEval : ∀ b x, φ (r b) x = ψ b (f x)) (n : ℕ) (form : ⋀[B]^n Ω[B⁄ℂ]) :
    Smooth.CochainMap.smoothFormMap φ hφ n
        ((Exterior.Forms.exteriorFormsEquiv A n).symm
          (Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham.formsMap (CommAlgCat.ofHom r) n form)) =
      Algebra.SmoothManifoldForm.pullback f hf
        (Smooth.CochainMap.smoothFormMap ψ hψ n ((Exterior.Forms.exteriorFormsEquiv B n).symm form)) := by
  let a := (Exterior.Forms.exteriorFormsEquiv B n).symm form
  have h := Exterior.Forms.exteriorFormsEquiv_naturality B r n a
  change Exterior.Forms.exteriorFormsEquiv A n (Algebraic.Forms.pullback r n a) =
    Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham.formsMap (CommAlgCat.ofHom r) n
      (Exterior.Forms.exteriorFormsEquiv B n ((Exterior.Forms.exteriorFormsEquiv B n).symm form)) at h
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h, LinearEquiv.symm_apply_apply]
  exact Smooth.CochainNaturality.smoothFormMap_naturality φ hφ ψ hψ r f hf hEval n a

#print axioms algebraicUnitLogarithmic_mul
#print axioms smoothFormMap_kaehlerExterior_naturality

end
end MumfordUpstream.LogarithmicMeridian
