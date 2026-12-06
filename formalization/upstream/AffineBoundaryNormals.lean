import MumfordUpstream.NativeAffineTangentQuotient
import MumfordUpstream.BoundaryNormalLinearMap

/-! The expected codimension of a smooth scheme intersection makes
the chosen regular normal equations independent at the actual point. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open MumfordUpstream.AffineTangentDualNumber
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open Function
open scoped Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]

private abbrev E (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] :=
  Fin (genericDifferentialRank ℂ A) → ℂ

def affineNormalDifferential (x : affineComplexPoints A) (a : A) : E A →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, E A) 𝓘(ℂ, ℂ) (affineComplexPoints.eval a) x

theorem affineNormalDifferential_apply (x : affineComplexPoints A) (a : A) (v : E A) :
    affineNormalDifferential x a v = nativeAffineTangentDerivation x v a :=
  (nativeAffineTangentDerivation_apply x v a).symm

theorem affineDivisor_exists_normalEquation (I : Ideal A) [IsDomain (A ⧸ I)]
    [Algebra.Smooth ℂ (A ⧸ I)] (y : affineComplexPoints (A ⧸ I))
    (hDim : genericDifferentialRank ℂ (A ⧸ I) + 1 = genericDifferentialRank ℂ A) :
    ∃ a ∈ I, affineNormalDifferential (y.comp (Ideal.Quotient.mkₐ ℂ I)) a ≠ 0 ∧
      (affineNormalDifferential (y.comp (Ideal.Quotient.mkₐ ℂ I)) a).ker =
        (nativeAffineDifferential (Ideal.Quotient.mkₐ ℂ I) y).range := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ I
  let x := y.comp q
  let L := nativeAffineDifferential q y
  have hInj : Injective L :=
    SmoothClosedImmersion.mfderiv_smoothDomain_comap_injective_of_surjective q Ideal.Quotient.mk_surjective y
  have hRange : Module.finrank ℂ L.range = genericDifferentialRank ℂ (A ⧸ I) := by
    change Module.finrank ℂ L.toLinearMap.range = _
    rw [LinearMap.finrank_range_of_inj hInj,Module.finrank_fin_fun]
  have hAt : ∃ a ∈ I, affineNormalDifferential x a ≠ 0 := by
    by_contra! h
    have hL : Surjective L := by
      intro v
      apply (nativeAffineTangent_quotient_lifts_iff I y v).mpr
      intro a ha
      have he := DFunLike.congr_fun (h a ha) v
      rw [affineNormalDifferential_apply, ContinuousLinearMap.zero_apply] at he
      exact he
    have hTop : L.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hL
    have hr := hRange
    change Module.finrank ℂ L.toLinearMap.range = _ at hr
    rw [hTop,finrank_top,Module.finrank_fin_fun] at hr
    omega
  obtain ⟨a,ha,hD⟩ := hAt
  let N := affineNormalDifferential x a
  have hNL : L.range ≤ N.ker := by
    rintro v ⟨w,rfl⟩
    change affineNormalDifferential x a (L w) = 0
    rw [affineNormalDifferential_apply]
    exact (nativeAffineTangent_quotient_lifts_iff I y (L w)).mp ⟨w,rfl⟩ a ha
  have hNS : Surjective N := by
    obtain ⟨v,hv⟩ : ∃ v, N v ≠ 0 := by
      by_contra! hz
      exact hD (ContinuousLinearMap.ext (by simpa only [ContinuousLinearMap.zero_apply] using hz))
    intro z
    exact ⟨(z/(N v)) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hNDim := N.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hNS,finrank_top,Module.finrank_self,Module.finrank_fin_fun] at hNDim
  have hEq : Module.finrank ℂ L.range = Module.finrank ℂ N.ker := by
    change 1 + Module.finrank ℂ N.ker = _ at hNDim
    omega
  exact ⟨a,ha,hD,(Submodule.eq_of_le_of_finrank_eq hNL hEq).symm⟩

variable {ι F : Type} [Fintype ι] [AddCommGroup F] [Module ℂ F]

/-- At a smooth intersection of the expected codimension, one
normal equation from each component combines with any base map
whose differential is surjective on the intersection. -/
theorem affineBoundary_exists_jointDifferential
    (I : ι → Ideal A) [IsDomain (A ⧸ (⨆ i, I i))] [Algebra.Smooth ℂ (A ⧸ (⨆ i, I i))]
    (hDomains : ∀ i, IsDomain (A ⧸ I i)) (hSmooth : ∀ i, Algebra.Smooth ℂ (A ⧸ I i))
    (hCodim : ∀ i, letI := hDomains i
      genericDifferentialRank ℂ (A ⧸ I i) + 1 = genericDifferentialRank ℂ A)
    (hDim : genericDifferentialRank ℂ (A ⧸ (⨆ i, I i)) + Fintype.card ι = genericDifferentialRank ℂ A)
    (y : affineComplexPoints (A ⧸ (⨆ i, I i))) (f : E A →ₗ[ℂ] F)
    (hBase : Surjective (f.comp (nativeAffineDifferential (Ideal.Quotient.mkₐ ℂ (⨆ i, I i)) y).toLinearMap)) :
    ∃ a : ι → A, (∀ i, a i ∈ I i) ∧
      let N := LinearMap.pi (fun i => (affineNormalDifferential (y.comp (Ideal.Quotient.mkₐ ℂ (⨆ i, I i))) (a i)).toLinearMap)
      Surjective (f.prod N) := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ (⨆ i, I i)
  let x := y.comp q
  have hx (i : ι) (a : A) (ha : a ∈ I i) : x a = 0 := by
    change y (Ideal.Quotient.mk (⨆ i, I i) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le_iSup I i ha),map_zero]
  let yᵢ (i : ι) := Ideal.Quotient.liftₐ (I i) x (fun a ha => hx i a ha)
  have hPoint (i : ι) : (yᵢ i).comp (Ideal.Quotient.mkₐ ℂ (I i)) = x := by
    ext a
    rfl
  have hN (i : ι) :
      ∃ a ∈ I i, ∀ v : E A, affineNormalDifferential x a v = 0 ↔
        ∀ b ∈ I i, nativeAffineTangentDerivation x v b = 0 := by
    let _ := hDomains i
    let _ := hSmooth i
    obtain ⟨a,ha,_,hEq⟩ := affineDivisor_exists_normalEquation (I i) (yᵢ i) (hCodim i)
    refine ⟨a,ha,fun v => ?_⟩
    rw [hPoint i] at hEq
    have hker : v ∈ (affineNormalDifferential x a).ker ↔
        v ∈ (nativeAffineDifferential (Ideal.Quotient.mkₐ ℂ (I i)) (yᵢ i)).range := by rw [hEq]
    exact hker.trans (nativeAffineTangent_quotient_lifts_iff (I i) (yᵢ i) v)
  choose a ha hAt using hN
  let N := LinearMap.pi (fun i => (affineNormalDifferential x (a i)).toLinearMap)
  let L := nativeAffineDifferential q y
  have hKer : N.ker = L.toLinearMap.range := by
    ext v
    change (N v = 0) ↔ ∃ w, L w = v
    rw [nativeAffineTangent_intersection_lifts_iff I y]
    constructor
    · intro h i
      exact (hAt i v).mp (congrFun h i)
    · intro h
      funext i
      exact (hAt i v).mpr (h i)
  have hInj : Injective L :=
    SmoothClosedImmersion.mfderiv_smoothDomain_comap_injective_of_surjective q Ideal.Quotient.mk_surjective y
  have hDir : Module.finrank ℂ N.ker + Fintype.card ι = Module.finrank ℂ (E A) := by
    rw [hKer,LinearMap.finrank_range_of_inj hInj,Module.finrank_fin_fun,Module.finrank_fin_fun]
    exact hDim
  have hBase' : Surjective (f.comp N.ker.subtype) := by
    intro z
    obtain ⟨w,hw⟩ := hBase z
    refine ⟨⟨L w, ?_⟩,hw⟩
    rw [hKer]
    exact ⟨w,rfl⟩
  exact ⟨a,ha,jointBaseNormals_surjective N f hDir hBase'⟩

#print axioms affineDivisor_exists_normalEquation
#print axioms affineBoundary_exists_jointDifferential

end
end MumfordUpstream.RelativeBoundaryCoordinates
