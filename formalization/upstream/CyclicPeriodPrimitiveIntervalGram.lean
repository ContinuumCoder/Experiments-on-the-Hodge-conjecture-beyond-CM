import MumfordUpstream.CyclicPeriodPrimitiveCupTransport

/-! The precise interval Gram comparison needed for the determinant
of the native primitive compact Hermitian space. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Matrix Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ

instance compactPrimitiveDeckModule : Module (PrimitiveDeckField b) (P b p hp ζ hζ).range :=
  Module.compHom _ (compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ).toRingHom

theorem compactPrimitiveDeck_smul (a : PrimitiveDeckField b) (x : (P b p hp ζ hζ).range) :
    a • x = compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ a x := rfl

instance : IsScalarTower ℚ (PrimitiveDeckField b) (P b p hp ζ hζ).range := by
  apply IsScalarTower.of_algebraMap_smul
  intro q x
  rw [compactPrimitiveDeck_smul, AlgHom.commutes, Module.algebraMap_end_apply]

theorem compactPrimitiveDeck_finrank_six (h : IsPrimitiveRoot ζ b.coverDegree)
    (hForward : finrank ℂ (compactPeriodDeckEigenspace b p hp ζ hζ ζ) = 6)
    (hInverse : finrank ℂ (compactPeriodDeckEigenspace b p hp ζ hζ ζ⁻¹) = 6) :
    finrank (PrimitiveDeckField b) (P b p hp ζ hζ).range = 6 := by
  have hd := compactPeriodRationalPrimitiveProjector_finrank b p hp ζ hζ h
  rw [hForward, hInverse] at hd
  have hD := Module.finrank_mul_finrank ℚ (PrimitiveDeckField b) (P b p hp ζ hζ).range
  rw [primitiveDeckField_finrank, hd] at hD
  omega

/-- The Gram matrix for the original compact cup with the deck involution.
The first index is in the conjugate-linear argument. -/
def compactPrimitiveHermitianGram (e : Basis (Fin 6) (PrimitiveDeckField b) (P b p hp ζ hζ).range) :
    Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b) :=
  Matrix.of fun i j => compactPrimitiveHermitian b p hp ζ hζ (e j) (e i)

/-- The geometric Gram comparison needed on a single compact reference
curve. It compares the literal primitive cup form to the dual of the
specified Gaussian or Eisenstein interval matrix. -/
def HasCompactPrimitiveIntervalGram : Prop :=
  ∃ (e : Basis (Fin 6) (PrimitiveDeckField b) (P b p hp ζ hζ).range)
    (c : ℚ) (U : Matrix (Fin 6) (Fin 6) (PrimitiveDeckField b)), c ≠ 0 ∧ U.det ≠ 0 ∧
      compactPrimitiveHermitianGram b p hp ζ hζ e =
        (((primitiveDeckConjugation b).toRingHom.mapMatrix U)ᵀ *
          (algebraMap ℚ (PrimitiveDeckField b) c • (primitiveIntervalHermitianMatrix b)ᵀ⁻¹) * U)

theorem compactPrimitiveHermitianGram_norm_of_interval_comparison
    (h : HasCompactPrimitiveIntervalGram b p hp ζ hζ) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b) (P b p hp ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) := by
  obtain ⟨e,c,U,hc,hU,hGram⟩ := h
  exact ⟨e,hGram.symm ▸ primitiveIntervalHermitian_compact_dual_norm b c hc U hU⟩

/-- The norm class is transported by an actual deck-equivariant compact marking. -/
theorem compactPrimitiveHermitianGram_norm_of_marking {q : IncidenceIndex → ℂ}
    (hq : Function.Injective q)
    (g : schemePointSpace (compactPeriodVariety b p hp).toOver ≃ₜ schemePointSpace (compactPeriodVariety b q hq).toOver)
    (hg : ∀ x, g (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom x) =
      schemeComplexPointsFunctor.map (compactPeriodDeckOver b q hq ζ hζ).hom (g x))
    (h : ∃ e : Basis (Fin 6) (PrimitiveDeckField b) (P b q hq ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b q hq ζ hζ e)) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b) (P b p hp ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) := by
  obtain ⟨e,c,hc,_,hField,_,hHerm⟩ := compactPrimitiveHermitian_scale_of_marking b hp hq ζ hζ g hg
  obtain ⟨v,hv⟩ := h
  let eK : (P b q hq ζ hζ).range ≃ₗ[PrimitiveDeckField b] (P b p hp ζ hζ).range :=
    { toEquiv := e.toEquiv
      map_add' := e.map_add
      map_smul' := fun a x => (hField a x).symm }
  refine ⟨v.map eK, ?_⟩
  have hM : compactPrimitiveHermitianGram b p hp ζ hζ (v.map eK) =
      algebraMap ℚ (PrimitiveDeckField b) c • compactPrimitiveHermitianGram b q hq ζ hζ v := by
    apply Matrix.ext
    intro i j
    change compactPrimitiveHermitian b p hp ζ hζ (e (v j)) (e (v i)) =
      algebraMap ℚ (PrimitiveDeckField b) c * compactPrimitiveHermitian b q hq ζ hζ (v j) (v i)
    exact hHerm (v j) (v i)
  rw [hM]
  exact (negativeDeterminantIsNorm_rationalScale b _ c hc).mp hv

/-- One verified interval Gram comparison suffices for every compact member
related to the reference by an actual deck-equivariant marking. -/
theorem compactPrimitiveHermitianGram_norm_of_marked_interval_comparison {q : IncidenceIndex → ℂ}
    (hq : Function.Injective q)
    (g : schemePointSpace (compactPeriodVariety b p hp).toOver ≃ₜ schemePointSpace (compactPeriodVariety b q hq).toOver)
    (hg : ∀ x, g (schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp ζ hζ).hom x) =
      schemeComplexPointsFunctor.map (compactPeriodDeckOver b q hq ζ hζ).hom (g x))
    (h : HasCompactPrimitiveIntervalGram b q hq ζ hζ) :
    ∃ e : Basis (Fin 6) (PrimitiveDeckField b) (P b p hp ζ hζ).range,
      NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ e) :=
  compactPrimitiveHermitianGram_norm_of_marking b p hp ζ hζ hq g hg
    (compactPrimitiveHermitianGram_norm_of_interval_comparison b q hq ζ hζ h)

#print axioms compactPrimitiveDeck_finrank_six
#print axioms compactPrimitiveHermitianGram_norm_of_marking
#print axioms compactPrimitiveHermitianGram_norm_of_marked_interval_comparison

end

end MumfordUpstream.CyclicPeriodCompactCurve
