import Mumford.CubicToricBlowupChartMap

/-! Every coordinate monomial of the smooth Newton chart appears as
a genuine degree-one ratio on the corresponding Rees chart. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Matrix
open OAI.AlgebraicGeometry.Resolution.Blowups
open scoped Matrix

noncomputable section
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

private def amplePrimitiveExponent (a : Fin 29) (i : Fin 5) : rayCharacterMonoid (maximalFace a) :=
  ampleRatioExponent a (Sum.inr (a,i))

private theorem amplePrimitiveExponent_val (a : Fin 29) (i : Fin 5) :
    (amplePrimitiveExponent a i).val = primitiveChartCharacter a i := by
  change ampleVertexCharacter a + primitiveChartCharacter a i - ampleVertexCharacter a = _
  abel

private theorem character_of_coordinates (a : Fin 29) (u : rayCharacterMonoid (maximalFace a)) :
    (∑ i, (chartCharacterPowers a u.val i).toNat • amplePrimitiveExponent a i) = u := by
  apply Subtype.ext
  change canonicalCharacterInclusion (maximalFace a) (∑ i, (chartCharacterPowers a u.val i).toNat • amplePrimitiveExponent a i) = u.val
  simp only [map_sum,map_nsmul,show ∀ i, canonicalCharacterInclusion (maximalFace a) (amplePrimitiveExponent a i) =
    primitiveChartCharacter a i from amplePrimitiveExponent_val a]
  have hPow (i : Fin 5) : ((chartCharacterPowers a u.val i).toNat : ℤ) = chartCharacterPowers a u.val i := by
    apply Int.toNat_of_nonneg
    rw [chartCharacterPowers_eq_pairing]
    exact u.property _ ((mem_chartRaySet a _).mpr ⟨i,rfl⟩)
  calc
    _ = chartCharacterOfPowers a (chartCharacterPowers a u.val) := by
      funext j
      simp [chartCharacterOfPowers,mulVec,dotProduct,chartInverse,Finset.sum_apply,Pi.smul_apply,
        primitiveChartCharacter,nsmul_eq_mul,hPow,mul_comm]
    _ = _ := chartCharacterOfPowers_characterPowers a _

private theorem prod_single_one {M : Type*} [AddCommMonoid M] (s : Finset (Fin 5)) (u : Fin 5 → M) :
    (∏ i ∈ s, AddMonoidAlgebra.single (u i) (1 : ℂ)) = AddMonoidAlgebra.single (∑ i ∈ s, u i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s h hs => rw [Finset.prod_insert h,Finset.sum_insert h,hs,AddMonoidAlgebra.single_mul_single,one_mul]

private theorem ampleChartBaseMap_constant (a : Fin 29) (r : ℂ) :
    ampleChartBaseMap a (C r) = algebraMap ℂ (AmpleChartRing a) r := by
  change AddMonoidAlgebra.mapDomain (positiveCharacterInRays (maximalFace a))
    (AddMonoidAlgebra.single 0 r) = _
  simp [AddMonoidAlgebra.mapDomain_single]

theorem ampleBlowupChartLift_surjective (a : Fin 29) : Function.Surjective (ampleBlowupChartLift a) := by
  intro s
  induction s using AddMonoidAlgebra.induction_on with
  | of u =>
    let n (i : Fin 5) := (chartCharacterPowers a u.val i).toNat
    let v (i : Fin 5) := ExceptionalIdeal.Construction.blowupChartRatio ampleMonomialIdeal (ampleVertexGenerator a)
      ⟨ampleGeneratorMonomial (Sum.inr (a,i)),ampleGeneratorMonomial_mem (Sum.inr (a,i))⟩
    refine ⟨∏ i, v i ^ n i,?_⟩
    change ampleBlowupChartLift a (∏ i, v i ^ n i) = AddMonoidAlgebra.single u 1
    have hv (i : Fin 5) : ampleBlowupChartLift a (v i) = AddMonoidAlgebra.single (amplePrimitiveExponent a i) 1 :=
      ampleBlowupChartLift_ratios a (Sum.inr (a,i))
    rw [map_prod]
    calc
      _ = ∏ i, AddMonoidAlgebra.single (n i • amplePrimitiveExponent a i) (1 : ℂ) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [map_pow (ampleBlowupChartLift a),hv,AddMonoidAlgebra.single_pow,one_pow]
      _ = AddMonoidAlgebra.single (∑ i, n i • amplePrimitiveExponent a i) 1 := prod_single_one _ _
      _ = _ := congrArg (fun v => AddMonoidAlgebra.single v (1 : ℂ)) (character_of_coordinates a u)
  | add s t hs ht =>
    obtain ⟨x,rx⟩ := hs
    obtain ⟨y,ry⟩ := ht
    exact ⟨x+y,by rw [(ampleBlowupChartLift a).map_add, rx, ry]⟩
  | smul r s hs =>
    obtain ⟨x,rx⟩ := hs
    refine ⟨Blowup.Charts.Construction.blowupChartConstants ampleMonomialIdeal (ampleVertexGenerator a)
      (C r) * x,?_⟩
    rw [map_mul,ampleBlowupChartLift_constants,ampleChartBaseMap_constant,rx,Algebra.smul_def]

def ampleBlowupChartIso (a : Fin 29) : AmpleBlowupChart a ≃+* AmpleChartRing a :=
  RingEquiv.ofBijective (ampleBlowupChartLift a)
    ⟨ampleBlowupChartLift_injective a,ampleBlowupChartLift_surjective a⟩

#print axioms ampleBlowupChartLift_surjective
#print axioms ampleBlowupChartIso

end
end Mumford.Cubic.Toric
