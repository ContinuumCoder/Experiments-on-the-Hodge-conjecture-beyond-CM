import Mathlib.RingTheory.DualNumber
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.RegularChartTangent
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothClosedImmersion
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ImmersionChartDerivative

/-! First-order points give a common algebraic description of native
affine tangent vectors and of their restriction to closed subschemes. -/

namespace MumfordUpstream.AffineTangentDualNumber

open TrivSqZeroExt
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open Set Filter Function ChartedSpace
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {A : Type} [CommRing A] [Algebra ℂ A]

def dualPoint (x : affineComplexPoints A) (δ : letI := x.toRingHom.toAlgebra; Derivation ℂ A ℂ) :
    A →ₐ[ℂ] DualNumber ℂ := by
  let _ := x.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq fun a => (x.commutes a).symm
  refine
    { toFun := fun a => ⟨x a, δ a⟩
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_ }
  · apply TrivSqZeroExt.ext <;> simp
  · intro a b
    apply TrivSqZeroExt.ext
    · exact map_mul x a b
    · exact (δ.leibniz a b).trans (by
        change x a * δ b + x b * δ a = _
        rw [snd_mul, fst_mk, fst_mk, snd_mk, snd_mk, smul_eq_mul, op_smul_eq_mul]
        ring)
  · apply TrivSqZeroExt.ext <;> simp
  · intro a b
    apply TrivSqZeroExt.ext <;> simp
  · intro a
    apply TrivSqZeroExt.ext
    · exact x.commutes a
    · exact δ.map_algebraMap a

theorem dualPoint_mem_ker (x : affineComplexPoints A)
    (δ : letI := x.toRingHom.toAlgebra; Derivation ℂ A ℂ) (a : A) :
    a ∈ RingHom.ker (dualPoint x δ).toRingHom ↔ x a = 0 ∧ δ a = 0 := by
  let _ := x.toRingHom.toAlgebra
  rw [RingHom.mem_ker]
  change (⟨x a, δ a⟩ : DualNumber ℂ) = 0 ↔ _
  constructor
  · intro h
    exact ⟨congrArg fst h, congrArg snd h⟩
  · rintro ⟨h₁,h₂⟩
    exact TrivSqZeroExt.ext h₁ h₂

/-- The infinitesimal point descends precisely when it annihilates all
the specified ideals, so the same condition describes their sum. -/
theorem dualPoint_descends_sum {ι : Type*} (I : ι → Ideal A) (x : affineComplexPoints A)
    (δ : letI := x.toRingHom.toAlgebra; Derivation ℂ A ℂ)
    (h : ∀ i a, a ∈ I i → x a = 0 ∧ δ a = 0) :
    ∃ y : A ⧸ (⨆ i, I i) →ₐ[ℂ] DualNumber ℂ,
      y.comp (Ideal.Quotient.mkₐ ℂ (⨆ i, I i)) = dualPoint x δ := by
  let f := dualPoint x δ
  have hI : (⨆ i, I i) ≤ RingHom.ker f.toRingHom := iSup_le fun i a ha => (dualPoint_mem_ker x δ a).mpr (h i a ha)
  exact ⟨Ideal.Quotient.liftₐ _ f hI, rfl⟩

variable [IsDomain A] [Algebra.Smooth ℂ A]

private abbrev E := Fin (genericDifferentialRank ℂ A) → ℂ

def nativeAffineTangentDerivation (x : affineComplexPoints A) (v : E (A := A)) :
    letI := x.toRingHom.toAlgebra
    Derivation ℂ A ℂ := by
  let _ := x.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq fun a => (x.commutes a).symm
  let c := chartAt (E (A := A)) x
  have hC : c ∈ SmoothSchemeManifold.affineRegularAtlas A (genericDifferentialRank ℂ A) :=
    chart_mem_atlas _ _
  have hx : x ∈ c.source := mem_chart_source _ _
  exact AnalyticDerivation.Constructions.analyticChartDerivation x (fun _ => rfl) c hx
    (fun a => ((hC.1 a).contDiffAt (c.open_target.mem_nhds (c.map_source hx))).differentiableAt
      (by decide)) v

theorem nativeAffineTangentDerivation_apply (x : affineComplexPoints A) (v : E (A := A)) (a : A) :
    nativeAffineTangentDerivation x v a =
      mfderiv 𝓘(ℂ, E (A := A)) 𝓘(ℂ, ℂ) (affineComplexPoints.eval a) x v := by
  let c := chartAt (E (A := A)) x
  have h : (mfderiv 𝓘(ℂ, E (A := A)) 𝓘(ℂ, ℂ) (affineComplexPoints.eval a) x : E (A := A) →L[ℂ] ℂ) =
      fderiv ℂ (fun z => c.symm z a) (c x) :=
    ImmersionChartDerivative.mfderiv_eq_preferredChartDerivative
      ((SmoothAffineMaps.contMDiff_smoothDomain_eval a ω).mdifferentiableAt (by decide))
  exact (congrArg (fun L : E (A := A) →L[ℂ] ℂ => L v) h).symm

theorem nativeAffineTangentDerivation_surjective (x : affineComplexPoints A) :
    Function.Surjective (nativeAffineTangentDerivation x) := by
  let _ := x.toRingHom.toAlgebra
  intro δ
  let c := chartAt (E (A := A)) x
  obtain ⟨v,hv⟩ := RegularChartTangent.Constructions.exists_tangent_in_regular_chart c (chart_mem_atlas _ _)
    x (mem_chart_source _ _) δ
  refine ⟨v, Derivation.ext (fun a => ?_)⟩
  exact hv a

theorem nativeAffineTangentDerivation_injective (x : affineComplexPoints A) :
    Function.Injective (nativeAffineTangentDerivation x) := by
  let _ := x.toRingHom.toAlgebra
  intro v w huv
  let c := chartAt (E (A := A)) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hC : c ∈ SmoothSchemeManifold.affineRegularAtlas A (genericDifferentialRank ℂ A) :=
    chart_mem_atlas _ _
  obtain ⟨g,hg,hcoords⟩ := hC.2
  have hEval (a : A) :
      fderiv ℂ (fun z => c.symm z a) (c x) v = fderiv ℂ (fun z => c.symm z a) (c x) w :=
    congrArg (fun δ : Derivation ℂ A ℂ => δ a) huv
  have hd (a : A) : DifferentiableAt ℂ (fun z => c.symm z a) (c x) :=
    ((hC.1 a).contDiffAt (c.open_target.mem_nhds (c.map_source hx))).differentiableAt (by decide)
  funext i
  obtain ⟨a,k,ha⟩ := hcoords i
  let p (z : E (A := A)) : ℂ := c.symm z a
  let q (z : E (A := A)) : ℂ := (c.symm z g) ^ k
  have hEq : (fun z : E (A := A) => z i) =ᶠ[𝓝 (c x)] fun z => p z / q z := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with z hz
    exact (congrFun (c.right_inv hz) i).symm.trans (ha _ (c.map_target hz))
  have hD := hEq.fderiv_eq (𝕜 := ℂ)
  rw [(hasFDerivAt_apply i (c x)).fderiv] at hD
  have hQ : fderiv ℂ q (c x) v = fderiv ℂ q (c x) w := by
    dsimp only [q]
    rw [fderiv_fun_pow k (hd g)]
    simp only [ContinuousLinearMap.smul_apply, hEval g]
  have hNZ : q (c x) ≠ 0 := by
    change (c.symm (c x) g)^k ≠ 0
    rw [c.left_inv hx]
    exact pow_ne_zero _ (hg _ hx)
  let r : E (A := A) → ℂ := Inv.inv ∘ q
  have hInv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) (q (c x)) := differentiableAt_inv hNZ
  have hqD : DifferentiableAt ℂ q (c x) := (hd g).pow k
  have hrD : DifferentiableAt ℂ r (c x) := hInv.comp _ hqD
  have hR : fderiv ℂ r (c x) v = fderiv ℂ r (c x) w := by
    rw [show r = (fun z : ℂ => z⁻¹) ∘ q from rfl, fderiv_comp _ hInv hqD,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,hQ]
  have hProd : fderiv ℂ (fun z => p z / q z) (c x) v = fderiv ℂ (fun z => p z / q z) (c x) w := by
    simp only [div_eq_mul_inv]
    change fderiv ℂ (fun z => p z * r z) (c x) v = fderiv ℂ (fun z => p z * r z) (c x) w
    rw [fderiv_fun_mul (hd a) hrD]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hR, p, hEval a]
  exact (DFunLike.congr_fun hD v).trans (hProd.trans (DFunLike.congr_fun hD w).symm)

#print axioms dualPoint_descends_sum
#print axioms nativeAffineTangentDerivation_surjective
#print axioms nativeAffineTangentDerivation_injective

end
end MumfordUpstream.AffineTangentDualNumber
