import MumfordUpstream.RelativeHypersurfaceSmoothPoint
import MumfordUpstream.CubicRelativeExceptionalOpen

/-! Transversality of a specialized strict equation detects relative smoothness of the actual Newton chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {A : Type} [CommRing A] [IsNoetherianRing A]
private abbrev P := MvPolynomial (Fin 5) A
private abbrev quotient (g : P (A := A)) := Ideal.Quotient.mk (Ideal.span {g})

omit [IsNoetherianRing A] in
/-- A geometric point above the origin of the toric modification has
the exact ordinary chart coordinates in the specialized strict polynomial. -/
theorem relativeNewtonPoint_coordinates (e : A →+* ℂ) (k : Fin 29) (g : P (A := A))
    (χ : hypersurfaceRing g →+* ℂ) (he : χ.comp (algebraMap A (hypersurfaceRing g)) = e)
    (hOrigin : ((χ.comp (quotient g)).comp (relativeToricBaseMap k).toRingHom) =
      (eval (0 : Fin 5 → ℂ)).comp (MvPolynomial.map e)) :
    ∃ y : Fin 5 → ℂ, χ.comp (quotient g) = (eval y).comp (MvPolynomial.map e) ∧
      monomialMap k y = 0 ∧ eval y (g.map e) = 0 := by
  let Q := hypersurfaceRing g
  let q := quotient g
  let y : Fin 5 → ℂ := fun i => χ (q (X i))
  have hEvalHom : χ.comp q = (eval y).comp (MvPolynomial.map e) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change χ (algebraMap A Q a) = eval y ((MvPolynomial.map e) (C a))
      rw [MvPolynomial.map_C,eval_C]
      exact RingHom.congr_fun he a
    · intro i
      simp only [RingHom.comp_apply,MvPolynomial.map_X,eval_X]
      rfl
  have hEval (z : P (A := A)) : χ (q z) = eval y (z.map e) := RingHom.congr_fun hEvalHom z
  have hq : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hg : eval y (g.map e) = 0 := by rw [← hEval g,hq,map_zero]
  have hy : monomialMap k y = 0 := by
    funext i
    have hBase : χ (q (relativeToricBaseMap k (X (variableIndex i)))) =
        eval (0 : Fin 5 → ℂ) ((MvPolynomial.map e) (X (variableIndex i))) :=
      RingHom.congr_fun hOrigin _
    rw [hEval,MvPolynomial.map_X,eval_X] at hBase
    simpa only [relativeToricBaseMap,aeval_X,map_prod,map_pow,MvPolynomial.map_X,eval_X,monomialMap,naturalWeight,Pi.zero_apply] using hBase
  exact ⟨y,hEvalHom,hy,hg⟩

/-- The differential is computed at the actual point of the relative
hypersurface, using its algebraic specialization to the complex fibre. -/
theorem relativeNewtonSmoothPoint (e : A →+* ℂ) (k : Fin 29) (g : P (A := A))
    (χ : hypersurfaceRing g →+* ℂ) (he : χ.comp (algebraMap A (hypersurfaceRing g)) = e)
    (hOrigin : ((χ.comp (quotient g)).comp (relativeToricBaseMap k).toRingHom) =
      (eval (0 : Fin 5 → ℂ)).comp (MvPolynomial.map e))
    (h : ∀ y : Fin 5 → ℂ, monomialMap k y = 0 → eval y (g.map e) = 0 →
      ∃ i : Fin 5, eval y (pderiv i (g.map e)) ≠ 0) :
    Spec.map (CommRingCat.ofHom χ) (IsLocalRing.closedPoint ℂ) ∈ (relativeHypersurfaceStructure g).smoothLocus := by
  obtain ⟨y,hEvalHom,hy,hg⟩ := relativeNewtonPoint_coordinates e k g χ he hOrigin
  let q := quotient g
  have hEval (z : P (A := A)) : χ (q z) = eval y (z.map e) := RingHom.congr_fun hEvalHom z
  obtain ⟨i,hi⟩ := h y hy hg
  apply relativeHypersurface_mem_smoothLocus_of_partial
  change χ (q (pderiv i g)) ∉ IsLocalRing.maximalIdeal ℂ
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot,hEval,← pderiv_map]
  exact hi

#print axioms relativeNewtonPoint_coordinates
#print axioms relativeNewtonSmoothPoint

end
end MumfordUpstream.CubicAmbientTopology
