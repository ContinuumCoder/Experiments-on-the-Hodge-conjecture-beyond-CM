import MumfordUpstream.AffineRelativeBoundaryChart

/-! Analytic coordinates normal to an affine simple normal crossings
boundary, with no condition on a parameter map. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Function Filter Set ChartedSpace
open MumfordUpstream.AffineTangentDualNumber
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold ContDiff Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]
  {ι : Type} [Fintype ι]

private abbrev E (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] :=
  Fin (genericDifferentialRank ℂ A) → ℂ

/-- Actual component equations furnish analytic normal coordinates
even at a boundary point where the family parameter is critical. -/
theorem exists_affineAbsoluteBoundaryChart
    (I : ι → Ideal A) [IsDomain (A ⧸ (⨆ i, I i))] [Algebra.Smooth ℂ (A ⧸ (⨆ i, I i))]
    (hDomains : ∀ i, IsDomain (A ⧸ I i)) (hSmooth : ∀ i, Algebra.Smooth ℂ (A ⧸ I i))
    (hCodim : ∀ i, letI := hDomains i
      genericDifferentialRank ℂ (A ⧸ I i) + 1 = genericDifferentialRank ℂ A)
    (hDim : genericDifferentialRank ℂ (A ⧸ (⨆ i, I i)) + Fintype.card ι = genericDifferentialRank ℂ A)
    (y : affineComplexPoints (A ⧸ (⨆ i, I i))) :
    let x := y.comp (Ideal.Quotient.mkₐ ℂ (⨆ i, I i))
    let c := chartAt (E A) x
    ∃ a : ι → A,
      (∀ i, a i ∈ I i) ∧
      (∀ i, ∀ᶠ z in 𝓝 x,
        z ∈ range (affineComplexPoints.comap (Ideal.Quotient.mkₐ ℂ (I i))) ↔ z (a i) = 0) ∧
      let g : E A → (ι → ℂ) := fun z i => (c.symm z) (a i)
      ∃ e : OpenPartialHomeomorph (E A) ((ι → ℂ) × (fderiv ℂ g (c x)).ker),
        c x ∈ e.source ∧ (∀ z, (e z).1 = g z) ∧
        AnalyticAt ℂ e (c x) ∧ AnalyticAt ℂ e.symm (e (c x)) := by
  classical
  dsimp only
  let q := Ideal.Quotient.mkₐ ℂ (⨆ i, I i)
  let x := y.comp q
  let c := chartAt (E A) x
  let f : E A →ₗ[ℂ] (Fin 0 → ℂ) := 0
  have hBase : Surjective (f.comp (nativeAffineDifferential q y).toLinearMap) :=
    fun _ => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨a, ha, hJoint⟩ :=
    affineBoundary_exists_jointDifferential I hDomains hSmooth hCodim hDim y f hBase
  let u (b : A) : E A → ℂ := affineComplexPoints.eval b ∘ c.symm
  let g (z : E A) (i : ι) := u (a i) z
  have hA (b : A) : AnalyticAt ℂ (u b) (c x) := by
    apply ContDiffAt.analyticAt
    have hE := (SmoothAffineMaps.contMDiff_smoothDomain_eval b ω).contMDiffAt (x := x)
    rw [contMDiffAt_iff] at hE
    simpa [writtenInExtChartAt,u,c,extChartAt_coe_symm,extChartAt_coe,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using hE.2.contDiffAt (by simp)
  let N := ContinuousLinearMap.pi (fun i => affineNormalDifferential x (a i))
  have hDer : fderiv ℂ g (c x) = N := by
    apply HasFDerivAt.fderiv
    apply hasFDerivAt_pi.mpr
    intro i
    have hm := (SmoothAffineMaps.contMDiff_smoothDomain_eval (a i) ω).mdifferentiableAt
      (x := x) (by decide : (ω : ℕ∞ω) ≠ 0)
    exact (hA (a i)).differentiableAt.hasFDerivAt.congr_fderiv
      (ImmersionChartDerivative.mfderiv_eq_preferredChartDerivative hm).symm
  have hN : Surjective N := fun t => by
    obtain ⟨v, hv⟩ := hJoint (0, t)
    exact ⟨v, congrArg Prod.snd hv⟩
  refine ⟨a, ha, ?_, exists_analyticSubmersionCoordinate g (c x) (AnalyticAt.pi (fun i => hA (a i)))
    (hDer.symm ▸ hN)⟩
  intro i
  let _ := hDomains i
  let _ := hSmooth i
  let yᵢ : affineComplexPoints (A ⧸ I i) := Ideal.Quotient.liftₐ (I i) x
    (fun z hz => by
      change y (Ideal.Quotient.mk (⨆ i, I i) z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le_iSup I i hz),map_zero])
  have hPoint : yᵢ.comp (Ideal.Quotient.mkₐ ℂ (I i)) = x := by ext z; rfl
  have hNormal : affineNormalDifferential x (a i) ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := hN (fun _ => 1)
    have hvi : affineNormalDifferential x (a i) v = 1 := congrFun hv i
    rw [h, zero_apply] at hvi
    exact zero_ne_one hvi
  have h := affineSmoothDivisor_eq_regularZero_near (I i) yᵢ (hCodim i) (ha i) (hPoint.symm ▸ hNormal)
  exact hPoint ▸ h

#print axioms exists_affineAbsoluteBoundaryChart

end

end MumfordUpstream.RelativeBoundaryCoordinates
