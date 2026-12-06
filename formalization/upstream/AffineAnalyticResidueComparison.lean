import MumfordUpstream.AffineResidueClosedSection
import MumfordUpstream.LogarithmicMixedSymbolRealization
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.CoefficientLinearity
import OAI.AlgebraicGeometry.Comparison.Betti.IteratedCovectorDeterminant

/-! The residue of the intrinsic algebraic numerator agrees with
normal contraction of its analytic realization. The comparison is
pointwise in an actual normalized transverse chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open CategoryTheory KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

attribute [local instance] Smooth.SymbolPointwise.tangentNormedGroup
  Smooth.SymbolPointwise.tangentNormedSpace

variable {A E M : Type} [CommRing A] [Algebra ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (φ : A →ₐ[ℂ] C(M,ℂ))
  (hφ : ∀ a : A, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (φ a))

/-- Evaluate a native algebraic exterior form via its actual
smooth de Rham realization on the given tuple of vectors. -/
def smoothExteriorAt (q : ℕ) (x : M) (v : Fin q → TangentSpace 𝓘(ℝ,E) x) :
    (⋀[A]^q Ω[A⁄ℂ]) →ₗ[ℂ] ℂ where
  toFun s := Smooth.CochainMap.smoothFormMap φ hφ q
    ((Exterior.Forms.exteriorFormsEquiv A q).symm s) x v
  map_add' s t := by
    simp only [map_add]
    rfl
  map_smul' c s := by
    simp only [map_smul]
    rfl

theorem smoothExteriorAt_smul (q : ℕ) (x : M) (v : Fin q → TangentSpace 𝓘(ℝ,E) x)
    (f : A) (η : ⋀[A]^q Ω[A⁄ℂ]) :
    smoothExteriorAt φ hφ q x v (f • η) = φ f x * smoothExteriorAt φ hφ q x v η := by
  change Smooth.CochainMap.smoothFormMap φ hφ q
      ((Exterior.Forms.exteriorFormsEquiv A q).symm (f • η)) x v = _
  have he : (Exterior.Forms.exteriorFormsEquiv A q).symm (f • η) =
      f • (Exterior.Forms.exteriorFormsEquiv A q).symm η :=
    (Algebraic.CoefficientAction.exteriorFormsCoefficientEquiv A q).symm.map_smul f η
  rw [he,Smooth.CoefficientLinearity.smoothFormMap_coefficient_smul]
  rfl

private theorem smoothExteriorAt_symbol (q : ℕ) (x : M)
    (v : Fin q → TangentSpace 𝓘(ℝ,E) x) (a : Fin (q+1) → A) :
    smoothExteriorAt φ hφ q x v (Exterior.Forms.exteriorFormsEquiv A q
      (Algebraic.Forms.formSymbol A a)) =
    φ (a 0) x * (Matrix.of (fun i j =>
      Smooth.SymbolPointwise.functionCovector φ hφ (a j.succ) x (fun _ => v i))).det := by
  change Smooth.CochainMap.smoothFormMap φ hφ q
    ((Exterior.Forms.exteriorFormsEquiv A q).symm
      (Exterior.Forms.exteriorFormsEquiv A q (Algebraic.Forms.formSymbol A a))) x v = _
  rw [LinearEquiv.symm_apply_apply,Smooth.CochainMap.smoothFormMap_symbol,
    Smooth.SymbolPointwise.smoothSymbol_covectors]
  erw [IteratedCovectorDeterminant.Smooth.iteratedCovectorWedge_eq_det]

/-- The native wedge of coordinate differentials realizes to the
determinant of their actual evaluated covectors. -/
theorem smoothExteriorAt_coordinateWedge (q : ℕ) (x : M)
    (v : Fin q → TangentSpace 𝓘(ℝ,E) x) (c : A) (a : Fin q → A) :
    smoothExteriorAt φ hφ q x v (c • exteriorPower.ιMulti A q (fun j => D ℂ A (a j))) =
      φ c x * (Matrix.of (fun i j =>
        Smooth.SymbolPointwise.functionCovector φ hφ (a j) x (fun _ => v i))).det := by
  let z : Fin (q+1) → A := Fin.cons c a
  have h := smoothExteriorAt_symbol φ hφ q x v z
  rw [Exterior.Forms.exteriorFormsEquiv_symbol] at h
  exact h

/-- Wedge multiplication by the differential of a normalized normal
equation contracts to the original tangential form, with sign +1. -/
theorem smoothExteriorAt_logNumeratorMap (q : ℕ) (x : M) (g : A)
    (N : TangentSpace 𝓘(ℝ,E) x) (v : Fin q → TangentSpace 𝓘(ℝ,E) x)
    (hN : Smooth.SymbolPointwise.functionCovector φ hφ g x (fun _ => N) = 1)
    (hv : ∀ i, Smooth.SymbolPointwise.functionCovector φ hφ g x (fun _ => v i) = 0)
    (η : ⋀[A]^q Ω[A⁄ℂ]) :
    smoothExteriorAt φ hφ (q+1) x (Fin.cons N v) (logNumeratorMap q g η) =
      smoothExteriorAt φ hφ q x v η := by
  let e := Exterior.Forms.exteriorFormsEquiv A q
  let L : Algebraic.Forms.Form A q →ₗ[ℂ] ℂ :=
    ((smoothExteriorAt φ hφ (q+1) x (Fin.cons N v)).comp
      ((logNumeratorMap q g).restrictScalars ℂ)).comp e.toLinearMap
  let R : Algebraic.Forms.Form A q →ₗ[ℂ] ℂ :=
    (smoothExteriorAt φ hφ q x v).comp e.toLinearMap
  have h : ∀ a : Algebraic.Forms.Form A q, L a = R a := by
    intro a
    obtain ⟨r,rfl⟩ := (Algebraic.Forms.relations A q).mkQ_surjective a
    induction r using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add r s hr hs => simp only [map_add,hr,hs]
    | single a c =>
      have hsingle : Finsupp.single a c = c • Algebraic.Forms.symbol A a := by
        simp [Algebraic.Forms.symbol]
      rw [hsingle,map_smul,map_smul,map_smul]
      apply congrArg (c • ·)
      change smoothExteriorAt φ hφ (q+1) x (Fin.cons N v)
          (logNumeratorMap q g (e (Algebraic.Forms.formSymbol A a))) =
        smoothExteriorAt φ hφ q x v (e (Algebraic.Forms.formSymbol A a))
      let a' : Fin (q+2) → A := Fin.cons (a 0) (Fin.cons g (a ∘ Fin.succ))
      have heq : logNumeratorMap q g (e (Algebraic.Forms.formSymbol A a)) =
          Exterior.Forms.exteriorFormsEquiv A (q+1) (Algebraic.Forms.formSymbol A a') := by
        dsimp only [e]
        rw [Exterior.Forms.exteriorFormsEquiv_symbol,Exterior.Forms.exteriorFormsEquiv_symbol,
          map_smul,logNumeratorMap_ιMulti]
        congr 1
        apply congrArg (exteriorPower.ιMulti A (q+1))
        funext j
        refine Fin.cases rfl (fun _ => rfl) j
      rw [heq,smoothExteriorAt_symbol,smoothExteriorAt_symbol]
      change φ (a 0) x * _ = φ (a 0) x * _
      congr 1
      rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
      simp [a',hN,hv,Function.comp_def]
      congr 1
  have ho := h (e.symm η)
  change smoothExteriorAt φ hφ (q+1) x (Fin.cons N v) (logNumeratorMap q g (e (e.symm η))) =
    smoothExteriorAt φ hφ q x v (e (e.symm η)) at ho
  simpa only [LinearEquiv.apply_symm_apply] using ho

/-- For any algebraic logarithmic numerator its normalized analytic
normal contraction is given by the algebraic residue representative.
The formula evaluates at the actual point of the divisor. -/
theorem smoothExteriorAt_of_logResidueRepresentative (q : ℕ) (x : M) (g : A)
    (N : TangentSpace 𝓘(ℝ,E) x) (v : Fin q → TangentSpace 𝓘(ℝ,E) x)
    (hg : φ g x = 0)
    (hN : Smooth.SymbolPointwise.functionCovector φ hφ g x (fun _ => N) = 1)
    (hv : ∀ i, Smooth.SymbolPointwise.functionCovector φ hφ g x (fun _ => v i) = 0)
    (w : ⋀[A]^(q+1) Ω[A⁄ℂ]) (η : ⋀[A]^q Ω[A⁄ℂ])
    (hw : logResidueRepresentative q g w η) :
    smoothExteriorAt φ hφ (q+1) x (Fin.cons N v) w =
      smoothExteriorAt φ hφ q x v η := by
  obtain ⟨k,rfl⟩ := hw
  rw [map_add,smoothExteriorAt_smul, hg,zero_mul,add_zero,
    smoothExteriorAt_logNumeratorMap φ hφ q x g N v hN hv]

#print axioms smoothExteriorAt_logNumeratorMap
#print axioms smoothExteriorAt_of_logResidueRepresentative

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
