import MumfordUpstream.ProjectiveClosedRotationCodifferential
import OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses
import OAI.Analysis.HodgeTheory.Decomposition.Dolbeault

/-! Exact smooth forms of type (3,1) on a smooth projective variety admit
a primitive of type (3,0). The proof uses the actual Green solution and
the two adjacent types in the derivative of a pure form. -/

namespace MumfordUpstream.ProjectivePureThreeOnePrimitive

open OAI
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.Analysis.HodgeTheory.Decomposition
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentHarmonicClasses.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.ComponentRotation.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Dolbeault.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.InfinitesimalTypeEigen.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Projectors.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open MumfordUpstream.ProjectiveClosedRotationCodifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (X : SmoothProjectivePresentation)

private def a : Bidegree 3 := ⟨(3, 0), rfl⟩
private def b : Bidegree 3 := ⟨(2, 1), rfl⟩
private def i : Bidegree 4 := ⟨(3, 1), rfl⟩
private def j : Bidegree 4 := ⟨(4, 0), rfl⟩

private theorem projected_derivative_zero (s : Bidegree 4) (t : Bidegree 3)
    (h₁ : s ≠ advanceHolomorphic t) (h₂ : s ≠ advanceAntiholomorphic t)
    (f : X.componentForms 3) (hf : f ∈ pureFormsAt X 3 t) :
    componentProjection X 4 s (X.componentExteriorDerivative 3 f) = 0 := by
  obtain ⟨u, v, hu, hv, hd⟩ := derivative_pure_decomposition (X := X) 3 t f hf
  rw [hd, map_add, componentProjection_on_pure X 4 s _ u hu,
    componentProjection_on_pure X 4 s _ v hv, ite_eq_right h₁, ite_eq_right h₂, add_zero]

private theorem projected_derivative_three_one (f : X.componentForms 3) :
    componentProjection X 4 i (X.componentExteriorDerivative 3 f) =
      componentProjection X 4 i (X.componentExteriorDerivative 3 (componentProjection X 3 a f)) +
      componentProjection X 4 i (X.componentExteriorDerivative 3 (componentProjection X 3 b f)) := by
  classical
  conv_lhs => rw [← sum_componentProjection X 3 f, map_sum, map_sum]
  have hsum := Finset.sum_subset (s₁ := {a,b}) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := fun t : Bidegree 3 =>
      componentProjection X 4 i (X.componentExteriorDerivative 3 (componentProjection X 3 t f))) (by
        intro t _ ht
        have ha : t ≠ a := fun h => ht (by simp [h])
        have hb : t ≠ b := fun h => ht (by simp [h])
        apply projected_derivative_zero X i t _ _ _ (componentProjection_pure X 3 t f)
        · intro h
          apply hb
          apply Subtype.ext
          apply Prod.ext
          · have hh := congrArg (fun s : Bidegree 4 => s.val.1) h
            change 3 = t.val.1 + 1 at hh
            change t.val.1 = 2
            omega
          · exact (congrArg (fun s : Bidegree 4 => s.val.2) h).symm
        · intro h
          apply ha
          apply Subtype.ext
          apply Prod.ext
          · exact (congrArg (fun s : Bidegree 4 => s.val.1) h).symm
          · have hh := congrArg (fun s : Bidegree 4 => s.val.2) h
            change 1 = t.val.2 + 1 at hh
            change t.val.2 = 0
            omega)
  rw [← hsum, Finset.sum_pair (by decide : a ≠ b)]

private theorem projected_derivative_four_zero (f : X.componentForms 3) :
    componentProjection X 4 j (X.componentExteriorDerivative 3 f) =
      componentProjection X 4 j (X.componentExteriorDerivative 3 (componentProjection X 3 a f)) := by
  classical
  conv_lhs => rw [← sum_componentProjection X 3 f, map_sum, map_sum]
  apply Finset.sum_eq_single a
  · intro t _ ht
    apply projected_derivative_zero X j t _ _ _ (componentProjection_pure X 3 t f)
    · intro h
      apply ht
      apply Subtype.ext
      apply Prod.ext
      · have hh := congrArg (fun s : Bidegree 4 => s.val.1) h
        change 4 = t.val.1 + 1 at hh
        change t.val.1 = 3
        omega
      · exact (congrArg (fun s : Bidegree 4 => s.val.2) h).symm
    · intro h
      have hq := congrArg (fun s : Bidegree 4 => s.val.2) h
      change 0 = t.val.2 + 1 at hq
      omega
  · simp

variable
  [∀ c : irreducibleComponents X.carrier, MeasurableSpace (X.componentVariety c).analyticSpace]
  [∀ c : irreducibleComponents X.carrier, BorelSpace (X.componentVariety c).analyticSpace]

private theorem pure_closed_green_solution (f : X.componentClosedForms 4)
    (hf : f.val ∈ pureFormsAt X 4 i) (hzero : X.closedFormBettiClass 4 f = 0) :
    ∃ g : X.componentForms 4, g ∈ pureFormsAt X 4 i ∧
      X.componentExteriorDerivative 4 g = 0 ∧
      X.componentExteriorDerivative 3 (componentCodifferential X 3 g) = f.val := by
  have hh : componentClosedHarmonicPart X 3 f = 0 := by
    apply componentHarmonicBettiClass_injective X 3
    rw [componentClosedHarmonicPart_class, hzero, map_zero]
  have hhv : ComponentHarmonic.Constructions.componentSmoothHarmonicPart X 3 f.val = 0 :=
    congrArg Subtype.val hh
  let g := componentProjection X 4 i (ComponentHarmonic.Constructions.componentSmoothGreen X 3 f.val)
  have hΔ : ComponentLaplacian.Constructions.componentPositiveLaplacian X 3 g = f.val := by
    dsimp only [g]
    rw [ComponentHarmonicTypes.Constructions.componentPositiveLaplacian_projection X 3 i,
      ComponentHarmonic.Constructions.componentSmoothGreen_laplacian, hhv, sub_zero,
      componentProjection_on_pure X 4 i i f.val hf, ite_eq_left rfl]
  have hclosed : X.componentExteriorDerivative 4 g = 0 := by
    funext c
    let V := X.componentVariety c
    have hcf := (X.mem_componentClosedForms_iff 4 f.val).mp f.property c
    change SmoothManifoldForm.d (f.val c) = 0 at hcf
    have he : SmoothManifoldForm.d (AdjointAlgebra.Constructions.projectiveCodifferential V 3 (g c)) +
        AdjointAlgebra.Constructions.projectiveCodifferential V 4 (SmoothManifoldForm.d (g c)) =
        f.val c := congrFun hΔ c
    have hzeroδ : AdjointAlgebra.Constructions.projectiveCodifferential V 4
        (SmoothManifoldForm.d (g c)) = 0 := by
      apply AdjointAlgebra.Constructions.coexact_closed_eq_zero V 4 _ (SmoothManifoldForm.d (g c)) rfl
      have h := congrArg (fun ω => SmoothManifoldForm.d ω) he
      rw [map_add, SmoothManifoldForm.d_squared, zero_add] at h
      exact h.trans hcf
    exact AdjointAlgebra.Constructions.exact_coclosed_eq_zero V 4 _ (g c) rfl hzeroδ
  refine ⟨g, componentProjection_pure X 4 i _, hclosed, ?_⟩
  have hsplit : ComponentLaplacian.Constructions.componentPositiveLaplacian X 3 g =
      X.componentExteriorDerivative 3 (componentCodifferential X 3 g) +
        componentCodifferential X 4 (X.componentExteriorDerivative 4 g) := by
    rfl
  rwa [hsplit, hclosed, map_zero, add_zero] at hΔ

/-- An exact smooth `(3,1)` form has an actual smooth `(3,0)` primitive. -/
theorem exists_pureThreeZero_primitive (f : X.componentClosedForms 4)
    (hf : f.val ∈ pureFormsAt X 4 i) (hzero : X.closedFormBettiClass 4 f = 0) :
    ∃ ω : X.componentPureForms 3 0, X.componentExteriorDerivative 3 ω.val = f.val := by
  obtain ⟨g, hg, hclosed, hd⟩ := pure_closed_green_solution X f hf hzero
  let θ := componentCodifferential X 3 g
  let θa := componentProjection X 3 a θ
  let θb := componentProjection X 3 b θ
  let A := componentProjection X 4 i (X.componentExteriorDerivative 3 θa)
  let B := componentProjection X 4 i (X.componentExteriorDerivative 3 θb)
  have hrot : X.componentExteriorDerivative 3 (componentRotation X 3 θ) =
      (2 * Complex.I) • f.val := by
    rw [componentExteriorDerivative_rotation_codifferential X 2 g hclosed,
      componentRotation_pure X 4 i g hg, map_smul, map_smul, hd]
    congr 1
    norm_num [typeRotationEigenvalue, i]
    ring
  have hsum : A + B = f.val := by
    rw [← projected_derivative_three_one X θ, hd,
      componentProjection_on_pure X 4 i i f.val hf, ite_eq_left rfl]
  have hsum_rot : (3 * Complex.I) • A + Complex.I • B = (2 * Complex.I) • f.val := by
    have h := congrArg (componentProjection X 4 i) hrot
    rw [projected_derivative_three_one X (componentRotation X 3 θ),
      componentProjection_rotation, componentProjection_rotation,
      map_smul, map_smul, map_smul, map_smul, map_smul,
      componentProjection_on_pure X 4 i i f.val hf, ite_eq_left rfl] at h
    have ha : typeRotationEigenvalue a = 3 * Complex.I := by
      norm_num [typeRotationEigenvalue, a]
      ring
    have hb : typeRotationEigenvalue b = Complex.I := by norm_num [typeRotationEigenvalue, b]
    simpa only [ha, hb, A, B, θa, θb] using h
  have hhalf : (2 : ℂ) • A = f.val := by
    have hmul : Complex.I • ((2 : ℂ) • A - f.val) = 0 := by
      have hcancel : (3 * Complex.I) • A + Complex.I • B - Complex.I • (A + B) =
          Complex.I • ((2 : ℂ) • A) := by
        module
      rw [smul_sub, ← hcancel, hsum_rot, hsum]
      module
    exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)
  have hfour : componentProjection X 4 j (X.componentExteriorDerivative 3 θa) = 0 := by
    rw [← projected_derivative_four_zero X θ, hd,
      componentProjection_on_pure X 4 j i f.val hf, ite_eq_right (by decide : j ≠ i)]
  have hθa : θa ∈ pureFormsAt X 3 a := componentProjection_pure X 3 a θ
  have hder : X.componentExteriorDerivative 3 θa = A := by
    obtain ⟨u, v, hu, hv, huv⟩ := derivative_pure_decomposition (X := X) 3 a θa hθa
    change u ∈ pureFormsAt X 4 j at hu
    change v ∈ pureFormsAt X 4 i at hv
    have hu0 : u = 0 := by
      rw [huv, map_add, componentProjection_on_pure X 4 j j u hu, ite_eq_left rfl,
        componentProjection_on_pure X 4 j i v hv, ite_eq_right (by decide : j ≠ i), add_zero] at hfour
      exact hfour
    dsimp only [A]
    rw [huv, hu0, zero_add, componentProjection_on_pure X 4 i i v hv, ite_eq_left rfl]
  refine ⟨⟨2 • θa, (pureFormsAt X 3 a).smul_mem 2 hθa⟩, ?_⟩
  change X.componentExteriorDerivative 3 (2 • θa) = f.val
  rwa [map_smul, hder]

#print axioms exists_pureThreeZero_primitive

end
end MumfordUpstream.ProjectivePureThreeOnePrimitive
