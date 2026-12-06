import MumfordUpstream.CurveIntersectionBaseChange

/-! The actual primitive projector preserves the homological support
over an open subset of the base of the compact curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Set TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
private abbrev Base := schemeComplexPoints compactPeriodParameterLine

/-- The open set on the compact curve lying over a given base open. -/
def compactPeriodOpenAbove (U : Opens Base) : Opens (X b p hp) :=
  ⟨q b p hp ⁻¹' U, U.isOpen.preimage (schemeComplexPoints.continuous_map _)⟩

private theorem compactPeriodDeckPointMap_mem_openAbove (U : Opens Base)
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
    (x : X b p hp) (hx : x ∈ compactPeriodOpenAbove b p hp U) :
    compactPeriodDeckPointMap b p hp ζ hζ x ∈ compactPeriodOpenAbove b p hp U := by
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
    (compactPeriodDeckPointMap b p hp ζ hζ x) ∈ U
  rw [compactPeriodDeckPoint_projection]
  exact hx

private abbrev H₁ (Y : TopCat) := (Evaluation.singularScalarChains (R := ℚ) Y).homology 1

private abbrev H₁Functor : TopCat.{0} ⥤ ModuleCat ℚ :=
  let F : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
    (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)
  TopCat.toSSet ⋙ F ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1

def compactPeriodOpenHomologyInclusion (K : Subfield ℂ) (U : Opens Base) :
    (K ⊗[ℚ] H₁ (TopCat.of (compactPeriodOpenAbove b p hp U))) →ₗ[K] compactPeriodScalarH1 K b p hp :=
  (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := X b p hp)
    (compactPeriodOpenAbove b p hp U)) 1).hom.baseChange K

theorem compactPeriodHomologyCharacterProjection_mem_open_range
    (K : Subfield ℂ) (U : Opens Base) (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (z : K)
    (u : compactPeriodScalarH1 K b p hp)
    (hu : u ∈ (compactPeriodOpenHomologyInclusion b p hp K U).range) :
    compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u ∈
      (compactPeriodOpenHomologyInclusion b p hp K U).range := by
  let V := compactPeriodOpenAbove b p hp U
  let i : TopCat.of V ⟶ X b p hp := Opens.inclusion' V
  let d := compactPeriodDeckPointMap b p hp ζ hζ
  have hd : ∀ x ∈ V, d x ∈ V := compactPeriodDeckPointMap_mem_openAbove b p hp U ζ hζ
  let e : TopCat.of V ⟶ TopCat.of V := TopCat.ofHom
    ⟨fun x => ⟨d x.val, hd x.val x.property⟩,
      (d.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hie : e ≫ i = i ≫ d := rfl
  let f := compactPeriodOpenHomologyInclusion b p hp K U
  let D := compactPeriodHomologyDeck K b p hp ζ hζ
  let E := (H₁Functor.map e).hom.baseChange K
  have he : D.comp f = f.comp E := by
    change ((H₁Functor.map d).hom.baseChange K).comp ((H₁Functor.map i).hom.baseChange K) =
      ((H₁Functor.map i).hom.baseChange K).comp ((H₁Functor.map e).hom.baseChange K)
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    have h := congrArg (fun k => (H₁Functor.map k).hom) hie.symm
    rw [Functor.map_comp, Functor.map_comp] at h
    exact congrArg (LinearMap.baseChange K) h
  have hD (x : compactPeriodScalarH1 K b p hp) (hx : x ∈ f.range) : D x ∈ f.range := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨E y, (LinearMap.congr_fun he y).symm⟩
  have hPow (k : ℕ) : (D^k) u ∈ f.range := by
    induction k with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hu
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hD _ ih
  change (((b.coverDegree : K)⁻¹ • ∑ k ∈ Finset.range b.coverDegree, z^k • D^k :
    Module.End K (compactPeriodScalarH1 K b p hp)) u) ∈ f.range
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  exact f.range.smul_mem _ (Submodule.sum_mem _ (fun k _ => f.range.smul_mem _ (hPow k)))

/-- Primitive projection of actual open-supported cycles has zero
intersection over disjoint base opens. -/
theorem compactPeriodProjectedIntersection_disjoint
    (K : Subfield ℂ) (U W : Opens Base) (hUW : Disjoint (U : Set Base) W)
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (z z' : K)
    (u v : compactPeriodScalarH1 K b p hp)
    (hu : u ∈ (compactPeriodOpenHomologyInclusion b p hp K U).range)
    (hv : v ∈ (compactPeriodOpenHomologyInclusion b p hp K W).range) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z u)
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z' v) = 0 := by
  obtain ⟨a, ha⟩ := compactPeriodHomologyCharacterProjection_mem_open_range b p hp K U ζ hζ z u hu
  obtain ⟨c, hc⟩ := compactPeriodHomologyCharacterProjection_mem_open_range b p hp K W ζ hζ z' v hv
  rw [← ha, ← hc]
  have hpre : Disjoint ((compactPeriodOpenAbove b p hp U : Opens (X b p hp)) : Set (X b p hp))
      (compactPeriodOpenAbove b p hp W : Opens (X b p hp)) := by
    exact hUW.preimage (q b p hp)
  exact compactPeriodCurveIntersectionForm_baseChange_disjoint b p hp K
    (compactPeriodOpenAbove b p hp U) (compactPeriodOpenAbove b p hp W) hpre a c

private def compactPeriodIntervalDifference (K : Subfield ℂ)
    (a : TopCat.I ⟶ X b p hp) (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
    (h₀ : compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow]) (a 0) = a 0)
    (h₁ : compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow]) (a 1) = a 1) :
    compactPeriodScalarH1 K b p hp :=
  (1 : K) ⊗ₜ[ℚ] ChainRepresentatives.chainClass _ 1
    (periodEdgeDifference (R := ℚ) a
      (compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow])) h₀ h₁)

private theorem compactPeriodIntervalDifference_mem_open_range
    (K : Subfield ℂ) (U : Opens Base)
    (a : TopCat.I ⟶ X b p hp) (ha : ∀ s, q b p hp (a s) ∈ U)
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1)
    (h₀ : compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow]) (a 0) = a 0)
    (h₁ : compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow]) (a 1) = a 1) :
    compactPeriodIntervalDifference b p hp K a ζ hζ h₀ h₁ ∈
      (compactPeriodOpenHomologyInclusion b p hp K U).range := by
  let V := compactPeriodOpenAbove b p hp U
  have hζ₂ : (ζ^2)^b.coverDegree = 1 := by rw [pow_right_comm, hζ, one_pow]
  obtain ⟨u, hu⟩ := periodEdgeDifference_in_open_image (K := ℚ) V a
    (compactPeriodDeckPointMap b p hp (ζ^2) hζ₂) ha
    (compactPeriodDeckPointMap_mem_openAbove b p hp U _ hζ₂) h₀ h₁
  refine ⟨(1 : K) ⊗ₜ[ℚ] u, ?_⟩
  change ((1 : K) ⊗ₜ[ℚ]
    singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := X b p hp) V) 1 u) = _
  exact congrArg (fun x => (1 : K) ⊗ₜ[ℚ] x) hu

/-- The projected closed differences of actual ramified interval lifts
have zero intersection when their base neighbourhoods are disjoint.
The two projections may use opposite characters of the same deck generator. -/
theorem compactPeriodProjectedIntervalIntersection_disjoint
    (K : Subfield ℂ) (U W : Opens Base) (hUW : Disjoint (U : Set Base) W)
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) (z z' : K)
    (a c : TopCat.I ⟶ X b p hp)
    (ha : ∀ s, q b p hp (a s) ∈ U) (hc : ∀ s, q b p hp (c s) ∈ W)
    (h₀ : compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow]) (a 0) = a 0)
    (h₁ : compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow]) (a 1) = a 1)
    (k₀ : compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow]) (c 0) = c 0)
    (k₁ : compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow]) (c 1) = c 1) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z
        ((1 : K) ⊗ₜ[ℚ] ChainRepresentatives.chainClass _ 1
          (periodEdgeDifference (R := ℚ) a
            (compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow])) h₀ h₁)))
      (compactPeriodHomologyCharacterProjection K b p hp ζ hζ z'
        ((1 : K) ⊗ₜ[ℚ] ChainRepresentatives.chainClass _ 1
          (periodEdgeDifference (R := ℚ) c
            (compactPeriodDeckPointMap b p hp (ζ^2) (by rw [pow_right_comm, hζ, one_pow])) k₀ k₁))) = 0 :=
  compactPeriodProjectedIntersection_disjoint b p hp K U W hUW ζ hζ z z' _ _
    (compactPeriodIntervalDifference_mem_open_range b p hp K U a ha ζ hζ h₀ h₁)
    (compactPeriodIntervalDifference_mem_open_range b p hp K W c hc ζ hζ k₀ k₁)

#print axioms compactPeriodHomologyCharacterProjection_mem_open_range
#print axioms compactPeriodProjectedIntersection_disjoint
#print axioms compactPeriodProjectedIntervalIntersection_disjoint

end

end MumfordUpstream.CyclicPeriodCompactCurve
