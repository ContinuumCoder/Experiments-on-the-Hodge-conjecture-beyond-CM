import MumfordUpstream.ComplexHypersurfaceSmoothPoint
import MumfordUpstream.CubicWitnessNewtonChartEquations
import Mumford.CubicToricTransverse

/-! The actual principal strict-divisor chart is smooth at each
complex point over the Newton origin. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

private theorem hypersurfacePoint_eval {ι : Type} (p : MvPolynomial ι ℂ)
    (χ : hypersurfaceRing p →ₐ[ℂ] ℂ) :
    χ.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {p})) =
      eval (fun i => χ (Ideal.Quotient.mk (Ideal.span {p}) (X i))) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, eval_C]
    change χ (algebraMap ℂ (hypersurfaceRing p) c) = c
    exact χ.commutes c
  · intro i
    simp

theorem mem_newtonStrictSmoothLocus_over_origin
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (k : Fin 29) :
    let p := strictPolynomial k (normalizedLocalPolynomial κ δ f + G)
    ∀ (χ : hypersurfaceRing p →ₐ[ℂ] ℂ),
      monomialMap k (fun i => χ (Ideal.Quotient.mk (Ideal.span {p}) (X i))) = 0 →
      Spec.map (CommRingCat.ofHom χ.toRingHom) (IsLocalRing.closedPoint ℂ) ∈
        (complexHypersurfaceStructure p).smoothLocus := by
  let p := strictPolynomial k (normalizedLocalPolynomial κ δ f + G)
  dsimp only
  intro χ hχ
  let q := Ideal.Quotient.mk (Ideal.span {p})
  let y : Fin 5 → ℂ := fun i => χ (q (X i))
  have hEval (a : MvPolynomial (Fin 5) ℂ) : χ (q a) = eval y a :=
    DFunLike.congr_fun (hypersurfacePoint_eval p χ) a
  have hP : eval y p = 0 := by
    rw [← hEval p, show q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))]
    exact χ.map_zero
  obtain ⟨i, _, hi⟩ := strictPolynomial_transverse_over_origin κ δ f hκ ht G hG k y hχ hP
  apply mem_hypersurfaceSmoothLocus_of_partial p i
  change q (pderiv i p) ∉ (IsLocalRing.closedPoint ℂ).asIdeal.comap χ.toRingHom
  change χ (q (pderiv i p)) ∉ IsLocalRing.maximalIdeal ℂ
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, hEval]
  exact hi

#print axioms mem_newtonStrictSmoothLocus_over_origin

theorem mem_newtonStrictSmoothLocus_of_specPoint
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (k : Fin 29) :
    let p := strictPolynomial k (normalizedLocalPolynomial κ δ f + G)
    ∀ (z : Spec (.of ℂ) ⟶ Spec (.of (hypersurfaceRing p))),
      z ≫ complexHypersurfaceStructure p = 𝟙 _ →
      z ≫ hypersurfaceInAmbient p ≫ witnessNewtonPolynomialChart k ≫ witnessNewtonToAmbient =
        Spec.map (CommRingCat.ofHom (eval (0 : Fin 5 → ℂ))) →
      z (IsLocalRing.closedPoint ℂ) ∈ (complexHypersurfaceStructure p).smoothLocus := by
  let p := strictPolynomial k (normalizedLocalPolynomial κ δ f + G)
  dsimp only
  intro z hZ hOrigin
  let A := hypersurfaceRing p
  let q := Ideal.Quotient.mk (Ideal.span {p})
  let c := CommRingCat.ofHom (algebraMap ℂ A)
  let v := CommRingCat.ofHom (chartToNewtonBaseRing k)
  let d := CommRingCat.ofHom q
  let t := CommRingCat.ofHom (eval (0 : Fin 5 → ℂ))
  obtain ⟨χ, hχ⟩ := Spec.map_surjective z
  have hSc : c ≫ χ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hχ]
    exact hZ
  let ψ : A →ₐ[ℂ] ℂ :=
    ⟨χ.hom, fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hSc) r⟩
  have hV : v ≫ d ≫ χ = t := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hχ]
    change (z ≫ hypersurfaceInAmbient p) ≫ Spec.map v = _
    rw [← witnessNewtonPolynomialChart_toAmbient, Category.assoc]
    exact hOrigin
  let y : Fin 5 → ℂ := fun i => ψ (q (X i))
  have hym : monomialMap k y = 0 := by
    funext j
    have hval := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hV) (X (variableIndex j))
    change ψ (q (chartToNewtonBaseRing k (X (variableIndex j)))) = eval (0 : Fin 5 → ℂ) (X _) at hval
    have he : ψ (q (chartToNewtonBaseRing k (X (variableIndex j)))) =
        eval y (chartToNewtonBaseRing k (X (variableIndex j))) :=
      DFunLike.congr_fun (hypersurfacePoint_eval p ψ) (chartToNewtonBaseRing k (X (variableIndex j)))
    rw [eval_X, he] at hval
    change eval y (chartPolynomialEquiv k (chartPullbackRing k Finset.univ (X (variableIndex j)))) = 0 at hval
    rw [chartPullbackRing_X] at hval
    simpa [monomialCoordinate, eval_monomial_eq_finite_product, monomialMap, naturalWeight] using hval
  rw [← hχ]
  exact mem_newtonStrictSmoothLocus_over_origin κ δ f hκ ht G hG k ψ hym

#print axioms mem_newtonStrictSmoothLocus_of_specPoint

end

end MumfordUpstream.CubicWitnessFiniteAffineAmbient
