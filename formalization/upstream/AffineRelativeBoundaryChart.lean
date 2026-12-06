import MumfordUpstream.AffineSmoothHypersurfaceEquality
import MumfordUpstream.AnalyticSubmersionCoordinate
import MumfordUpstream.RelativeSmoothAffineSubmersion
import Mathlib.RingTheory.RingHom.Smooth

/-! Joint analytic coordinates for a smooth affine family and its
scheme-theoretic normal crossings boundary. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Function Filter Set ChartedSpace
open MumfordUpstream.AffineTangentDualNumber
open MumfordUpstream.RelativeSmoothAffineCoordinate
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]

private abbrev E (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] :=
  Fin (genericDifferentialRank ℂ A) → ℂ

theorem affineSmoothParameter_differential_surjective {κ : Type} [Fintype κ] [DecidableEq κ]
    [Algebra (MvPolynomial κ ℂ) A] [IsScalarTower ℂ (MvPolynomial κ ℂ) A]
    [Algebra.Smooth (MvPolynomial κ ℂ) A] (x : affineComplexPoints A) (k : κ) :
    Surjective (affineNormalDifferential x (algebraMap (MvPolynomial κ ℂ) A (MvPolynomial.X k))) := by
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) k
  let F := relativeAffineCoordinate (A := A) (ι := κ)
  have hEq : affineNormalDifferential x (algebraMap (MvPolynomial κ ℂ) A (MvPolynomial.X k)) =
      p.comp (mfderiv 𝓘(ℂ, E A) 𝓘(ℂ, κ → ℂ) F x) := by
    have h := mfderiv_comp x (p.contMDiff.mdifferentiableAt (by decide : (ω : ℕ∞ω) ≠ 0))
      (relativeAffineCoordinate_contMDiff.mdifferentiableAt (by decide : (ω : ℕ∞ω) ≠ 0))
    rw [mfderiv_eq_fderiv, p.hasFDerivAt.fderiv] at h
    exact h
  rw [hEq]
  intro z
  obtain ⟨v,hv⟩ := relativeAffineCoordinate_mfderiv_surjective (ι := κ) x (fun _ => z)
  exact ⟨v,congrFun hv k⟩

theorem affineSmoothParameter_differential_surjective_of_hom {κ : Type} [Fintype κ] [DecidableEq κ]
    (a : MvPolynomial κ ℂ →ₐ[ℂ] A) (ha : a.toRingHom.Smooth) (x : affineComplexPoints A) (k : κ) :
    Surjective (affineNormalDifferential x (a (MvPolynomial.X k))) := by
  let : Algebra (MvPolynomial κ ℂ) A := a.toRingHom.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial κ ℂ) A := IsScalarTower.of_algebraMap_eq (fun z => (a.commutes z).symm)
  let : Algebra.Smooth (MvPolynomial κ ℂ) A := RingHom.smooth_algebraMap.mp ha
  exact affineSmoothParameter_differential_surjective x k

variable {ι : Type} [Fintype ι]

theorem exists_affineRelativeBoundaryChart
    (I : ι → Ideal A) [IsDomain (A ⧸ (⨆ i, I i))] [Algebra.Smooth ℂ (A ⧸ (⨆ i, I i))]
    (hDomains : ∀ i, IsDomain (A ⧸ I i)) (hSmooth : ∀ i, Algebra.Smooth ℂ (A ⧸ I i))
    (hCodim : ∀ i, letI := hDomains i
      genericDifferentialRank ℂ (A ⧸ I i) + 1 = genericDifferentialRank ℂ A)
    (hDim : genericDifferentialRank ℂ (A ⧸ (⨆ i, I i)) + Fintype.card ι = genericDifferentialRank ℂ A)
    (y : affineComplexPoints (A ⧸ (⨆ i, I i))) (b : A)
    (hBase : Surjective (affineNormalDifferential y (Ideal.Quotient.mk (⨆ i, I i) b))) :
    let x := y.comp (Ideal.Quotient.mkₐ ℂ (⨆ i, I i))
    let c := chartAt (E A) x
    ∃ a : ι → A,
      (∀ i, a i ∈ I i) ∧
      (∀ i, ∀ᶠ z in 𝓝 x,
        z ∈ range (affineComplexPoints.comap (Ideal.Quotient.mkₐ ℂ (I i))) ↔ z (a i) = 0) ∧
      let g : E A → ℂ × (ι → ℂ) := fun z => ((c.symm z) b,fun i => (c.symm z) (a i))
      ∃ e : OpenPartialHomeomorph (E A) ((ℂ × (ι → ℂ)) × (fderiv ℂ g (c x)).ker),
        c x ∈ e.source ∧ (∀ z, (e z).1 = g z) ∧
        AnalyticAt ℂ e (c x) ∧ AnalyticAt ℂ e.symm (e (c x)) := by
  classical
  dsimp only
  let q := Ideal.Quotient.mkₐ ℂ (⨆ i, I i)
  let x := y.comp q
  let c := chartAt (E A) x
  let f := affineNormalDifferential x b
  have hBase' : Surjective (f.toLinearMap.comp (nativeAffineDifferential q y).toLinearMap) := by
    convert hBase using 1
    ext v
    change affineNormalDifferential x b (nativeAffineDifferential q y v) =
      affineNormalDifferential y (q b) v
    rw [affineNormalDifferential_apply,affineNormalDifferential_apply]
    exact nativeAffineTangentDerivation_comp q y v b
  obtain ⟨a,ha,hJoint⟩ := affineBoundary_exists_jointDifferential I hDomains hSmooth hCodim hDim y
    f.toLinearMap hBase'
  let F (z : affineComplexPoints A) : ℂ × (ι → ℂ) := (z b,fun i => z (a i))
  let g := F ∘ c.symm
  let u (b' : A) : E A → ℂ := affineComplexPoints.eval b' ∘ c.symm
  have hA (b' : A) : AnalyticAt ℂ (u b') (c x) := by
    apply ContDiffAt.analyticAt
    have hE := (SmoothAffineMaps.contMDiff_smoothDomain_eval b' ω).contMDiffAt (x := x)
    rw [contMDiffAt_iff] at hE
    simpa [writtenInExtChartAt,u,c,extChartAt_coe_symm,extChartAt_coe,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using hE.2.contDiffAt (by simp)
  have hg : AnalyticAt ℂ g (c x) := (hA b).prod (AnalyticAt.pi (fun i => hA (a i)))
  let N := ContinuousLinearMap.pi (fun i => affineNormalDifferential x (a i))
  have hDer : fderiv ℂ g (c x) = f.prod N := by
    have hD (b' : A) : HasFDerivAt (u b') (affineNormalDifferential x b') (c x) := by
      have hm := (SmoothAffineMaps.contMDiff_smoothDomain_eval b' ω).mdifferentiableAt
        (x := x) (by decide : (ω : ℕ∞ω) ≠ 0)
      exact (hA b').differentiableAt.hasFDerivAt.congr_fderiv
        (ImmersionChartDerivative.mfderiv_eq_preferredChartDerivative hm).symm
    have hN : HasFDerivAt (fun z : E A => fun i => u (a i) z) N (c x) :=
      hasFDerivAt_pi.mpr (fun i => hD (a i))
    exact ((hD b).prodMk hN).fderiv
  have hSurj : Surjective (fderiv ℂ g (c x)) := by
    rw [hDer]
    exact hJoint
  refine ⟨a,ha,?_,exists_analyticSubmersionCoordinate g (c x) hg hSurj⟩
  intro i
  let _ := hDomains i
  let _ := hSmooth i
  let yᵢ : affineComplexPoints (A ⧸ I i) := Ideal.Quotient.liftₐ (I i) x
    (fun u hu => by
      change y (Ideal.Quotient.mk (⨆ i, I i) u) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le_iSup I i hu),map_zero])
  have hPoint : yᵢ.comp (Ideal.Quotient.mkₐ ℂ (I i)) = x := by ext u; rfl
  have hNormal : affineNormalDifferential x (a i) ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := hJoint (0,fun _ => 1)
    have hvi : affineNormalDifferential x (a i) v = 1 := congrFun (congrArg Prod.snd hv) i
    rw [h,zero_apply] at hvi
    exact zero_ne_one hvi
  have h := affineSmoothDivisor_eq_regularZero_near (I i) yᵢ (hCodim i) (ha i) (hPoint.symm ▸ hNormal)
  exact hPoint ▸ h

#print axioms affineSmoothParameter_differential_surjective
#print axioms affineSmoothParameter_differential_surjective_of_hom
#print axioms exists_affineRelativeBoundaryChart

end
end MumfordUpstream.RelativeBoundaryCoordinates
