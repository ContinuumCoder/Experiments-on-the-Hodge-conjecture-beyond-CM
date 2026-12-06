import MumfordUpstream.CubicWitnessNewtonFibreSmooth
import MumfordUpstream.CubicWitnessAffineCrossingCharts

/-! Ring-theoretic tests for the marked point of a Newton chart, obtained
from its actual complex scheme point. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.CubicAmbientTopology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem exists_evaluation_origin_of_nativePoint (k : Fin 29)
    {S : CommRingCat.{0}} (v : CommRingCat.of ChartPolynomials ⟶ S)
    (z : Spec (.of ℂ) ⟶ Spec S)
    (hℂ : z ≫ Spec.map v ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ChartPolynomials)) = 𝟙 _)
    (hOrigin : z ≫ Spec.map v ≫ witnessNewtonPolynomialChart k ≫ witnessNewtonToAmbient =
      Spec.map (CommRingCat.ofHom (eval (0 : Fin 5 → ℂ)))) :
    ∃ (η : S →+* ℂ) (y : Fin 5 → ℂ),
      z = Spec.map (CommRingCat.ofHom η) ∧ η.comp v.hom = eval y ∧ monomialMap k y = 0 := by
  obtain ⟨χ, hχ⟩ := Spec.map_surjective z
  let c := CommRingCat.ofHom (algebraMap ℂ ChartPolynomials)
  have hc : c ≫ v ≫ χ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_id, hχ]
    exact hℂ
  let y : Fin 5 → ℂ := fun i => χ.hom (v.hom (X i))
  have hEval : χ.hom.comp v.hom = eval y := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) r
      change χ.hom (v.hom (C r)) = r at hr
      rw [RingHom.comp_apply, eval_C]
      exact hr
    · intro i
      rw [eval_X]
      rfl
  let u := CommRingCat.ofHom (chartToNewtonBaseRing k)
  let o := CommRingCat.ofHom (eval (0 : Fin 5 → ℂ))
  have hv : u ≫ v ≫ χ = o := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hχ]
    change (z ≫ Spec.map v) ≫ Spec.map u = _
    rw [← witnessNewtonPolynomialChart_toAmbient, Category.assoc]
    exact hOrigin
  refine ⟨χ.hom,y,hχ.symm,hEval,?_⟩
  funext j
  have hVal := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hv) (X (variableIndex j))
  change χ.hom (v.hom (chartToNewtonBaseRing k (X (variableIndex j)))) = eval (0 : Fin 5 → ℂ) (X _) at hVal
  have he := DFunLike.congr_fun hEval (chartToNewtonBaseRing k (X (variableIndex j)))
  change χ.hom (v.hom (chartToNewtonBaseRing k (X (variableIndex j)))) =
    eval y (chartToNewtonBaseRing k (X (variableIndex j))) at he
  rw [eval_X, he] at hVal
  change eval y (chartPolynomialEquiv k (chartPullbackRing k Finset.univ (X (variableIndex j)))) = 0 at hVal
  rw [chartPullbackRing_X] at hVal
  simpa [monomialCoordinate, eval_monomial_eq_finite_product, monomialMap, naturalWeight] using hVal

theorem eval_eq_zero_of_hypersurfacePoint
    {S : CommRingCat.{0}} (g : S) (η : S →+* ℂ)
    (q : Spec (.of ℂ) ⟶ Spec (.of (hypersurfaceRing g)))
    (hq : q ≫ hypersurfaceInAmbient g = Spec.map (CommRingCat.ofHom η)) : η g = 0 := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective q
  let p := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g}))
  have hp : p ≫ φ = CommRingCat.ofHom η := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ]
    exact hq
  have hg := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp) g
  change φ.hom (Ideal.Quotient.mk (Ideal.span {g}) g) = η g at hg
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero] at hg
  exact hg.symm

#print axioms exists_evaluation_origin_of_nativePoint
#print axioms eval_eq_zero_of_hypersurfacePoint

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
