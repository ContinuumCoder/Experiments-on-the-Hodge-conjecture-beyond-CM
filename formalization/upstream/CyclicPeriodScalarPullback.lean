import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.CochainMap
import OAI.AlgebraicGeometry.Comparison.Betti.KaehlerEquivalence
import OAI.Analysis.DifferentialForms.Manifold.LocalPullback
import OAI.Analysis.DifferentialForms.Manifold.NormedSpace

/-! The actual degree-one symbol evaluated on a local smooth parameterization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Set OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, F) ∞ M]

private theorem smoothRealization_kaehler_lift {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : A →ₐ[ℂ] C(M, ℂ)) (hφ : ∀ a, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (φ a))
    (η : Ω[A⁄ℂ]) :
    letI := Smooth.FormRealization.formSectionModule φ hφ 1
    letI := Smooth.FormRealization.formSectionScalarTower φ hφ 1
    Smooth.CochainMap.smoothFormMap φ hφ 1 (KaehlerEquivalence.kaehlerToOneForm A η) =
      (Smooth.FormRealization.functionDerivation φ hφ).liftKaehlerDifferential η := by
  let := Smooth.FormRealization.formSectionModule φ hφ 1
  let := Smooth.FormRealization.formSectionScalarTower φ hφ 1
  obtain ⟨v, rfl⟩ := KaehlerDifferential.linearCombination_surjective ℂ A η
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single c a =>
    rw [Finsupp.linearCombination_single, KaehlerEquivalence.kaehlerToOneForm_smul_D,
      Smooth.CochainMap.smoothFormMap_one, KaehlerEquivalence.oneSymbol,
      Smooth.FormRealization.oneFormMap_symbol, map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
    rfl

/-- Multiplication of a Kähler differential by a regular function is
realized as pointwise multiplication of the actual smooth one-form. -/
theorem smoothRealization_kaehler_smul {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : A →ₐ[ℂ] C(M, ℂ)) (hφ : ∀ a, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (φ a))
    (a : A) (η : Ω[A⁄ℂ]) :
    Smooth.CochainMap.smoothFormMap φ hφ 1 (KaehlerEquivalence.kaehlerToOneForm A (a • η)) =
      Algebra.SmoothManifoldForm.smulByFunction (φ a) (hφ a)
        (Smooth.CochainMap.smoothFormMap φ hφ 1 (KaehlerEquivalence.kaehlerToOneForm A η)) := by
  let := Smooth.FormRealization.formSectionModule φ hφ 1
  let := Smooth.FormRealization.formSectionScalarTower φ hφ 1
  rw [smoothRealization_kaehler_lift, smoothRealization_kaehler_lift, map_smul]
  rfl

omit [IsManifold 𝓘(ℝ, F) ∞ M] in
private theorem scalarForm_pullback (f : M → ℂ) (g : E → M) :
    (Algebra.RawManifoldForm.ofScalar (E := F) f).pullback (E := E) g =
      Algebra.RawManifoldForm.ofScalar (E := E) (f ∘ g) := by
  funext x
  ext v
  rfl

private theorem scalarForm_exteriorDerivative_euclidean (f : E → ℂ) {S : Set E}
    (h : Algebra.IsSmoothManifoldFormOn (Algebra.RawManifoldForm.ofScalar (E := E) f) S)
    (hS : IsOpen S) {x : E} (hx : x ∈ S) :
    (Algebra.RawManifoldForm.ofScalar (E := E) f).exteriorDerivative.toNormedSpace x =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) (fderiv ℝ f x) := by
  let e := OpenPartialHomeomorph.refl E
  have he : e ∈ atlas E E := by
    rw [show e = chartAt E x from chartAt_self_eq.symm]
    exact chart_mem_atlas E x
  have hxS : x ∈ Algebra.manifoldFormChartDomain e S := ⟨trivial, hx⟩
  have hh := (Algebra.RawManifoldForm.ofScalar (E := E) f).exteriorDerivative_inChart_on hS h e he hxS
  rw [Algebra.RawManifoldForm.ofScalar_inChart, extDeriv_constOfIsEmpty] at hh
  simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq,
    Algebra.RawManifoldForm.inChart_refl] using hh

/-- A degree-one symbol is the value of its coefficient times the derivative
of its second function along the original real parameterization. -/
theorem pullback_oneSymbol_euclidean {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : A →ₐ[ℂ] C(M, ℂ)) (hφ : ∀ a, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (φ a))
    (a c : A) {g : E → M} {S : Set E} (hS : IsOpen S)
    (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g S) {x : E} (hx : x ∈ S)
    (v : Fin 1 → E) :
    ((Smooth.CochainMap.smoothFormMap φ hφ 1 (KaehlerEquivalence.oneSymbol A a c)).val.pullback
        (E := E) g).toNormedSpace x v =
      φ a (g x) * fderiv ℝ (fun z => φ c (g z)) x (v 0) := by
  rw [Smooth.CochainMap.smoothFormMap_one, KaehlerEquivalence.oneSymbol,
    Smooth.FormRealization.oneFormMap_symbol]
  let zero := Smooth.FormRealization.zeroFormMap φ hφ c
  have hz : zero.val = Algebra.RawManifoldForm.ofScalar (E := F) (φ c) := rfl
  have hMap : MapsTo g S univ := fun _ _ => trivial
  have hSm := zero.val.pullback_smooth_on hS isOpen_univ zero.smooth g hg hMap
  have hD := zero.val.exteriorDerivative_pullback_on hS isOpen_univ zero.smooth g hg hMap hx
  rw [hz, scalarForm_pullback] at hSm hD
  let vT (i : Fin 1) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v i)
  have hD' := congrArg (fun L => L vT) hD
  change (Algebra.RawManifoldForm.ofScalar (E := E) ((φ c) ∘ g)).exteriorDerivative.toNormedSpace x v =
    (Algebra.RawManifoldForm.ofScalar (E := F) (φ c)).exteriorDerivative.pullback (E := E) g x vT at hD'
  rw [scalarForm_exteriorDerivative_euclidean _ hSm hS hx] at hD'
  change φ a (g x) * (zero.val.exteriorDerivative.pullback (E := E) g) x vT = _
  rw [hz, ← hD']
  rfl

#print axioms pullback_oneSymbol_euclidean
#print axioms smoothRealization_kaehler_smul

end

end MumfordUpstream.CyclicPeriodCompactCurve
