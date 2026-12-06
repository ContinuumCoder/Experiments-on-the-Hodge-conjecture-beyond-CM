import MumfordUpstream.CartierLogDifferentialSheaf

/-! Adding a Cartier divisor multiplies each logarithmic numerator by
its local equation, with the corresponding new denominator. -/

namespace Mumford.Cubic

open Module KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] [Algebra ℂ A]

def logNumeratorAdditionalDivisor (q : ℕ) (g t : A) :
    logNumeratorLattice (K := ℂ) q t →ₗ[A] logNumeratorLattice (K := ℂ) q (g*t) :=
  ((LinearMap.lsmul A (⋀[A]^q Ω[A⁄ℂ]) g).comp (logNumeratorLattice q t).subtype).codRestrict
    (logNumeratorLattice q (g*t)) (fun w => by
      obtain ⟨v,hv⟩ := (mem_logNumeratorLattice q t w.val).mp w.property
      have hv' : logNumeratorMap q t w.val = t • v := Subtype.ext hv
      apply (mem_logNumeratorLattice q (g*t) _).mpr
      refine ⟨g • v + logNumeratorMap q g w.val,?_⟩
      apply congrArg Subtype.val (show logNumeratorMap q (g*t) (g • w.val) =
        (g*t) • (g • v + logNumeratorMap q g w.val) from ?_)
      rw [map_smul, logNumeratorMap_mul, hv', smul_add, smul_add]
      simp only [smul_smul, mul_comm])

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

theorem nativeLogDifferential_basis_independent
    (b : Basis ι A Ω[A⁄ℂ]) (b' : Basis κ A Ω[A⁄ℂ]) (q : ℕ)
    (t : A) (ht : IsRegular t) (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogDifferential b q t ht w = nativeLogDifferential b' q t ht w := by
  have h : logNumeratorQuotient b q t ht w = logNumeratorQuotient b' q t ht w := by
    apply exterior_smul_injective b (q+1) ht
    change t • logNumeratorQuotient b q t ht w = t • logNumeratorQuotient b' q t ht w
    rw [logNumeratorQuotient_spec, logNumeratorQuotient_spec]
  apply Subtype.ext
  change nativeExteriorDerivative A q w.val - logNumeratorQuotient b q t ht w =
    nativeExteriorDerivative A q w.val - logNumeratorQuotient b' q t ht w
  rw [h]

theorem logNumeratorAdditionalDivisor_differential (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ)
    (g t : A) (hg : IsRegular g) (ht : IsRegular t) (w : logNumeratorLattice (K := ℂ) q t) :
    nativeLogDifferential b q (g*t) (hg.mul ht) (logNumeratorAdditionalDivisor q g t w) =
      logNumeratorAdditionalDivisor (q+1) g t (nativeLogDifferential b q t ht w) := by
  let w' := logNumeratorAdditionalDivisor q g t w
  let η := logNumeratorQuotient b q t ht w
  have he : logNumeratorQuotient b q (g*t) (hg.mul ht) w' = g • η + logNumeratorMap q g w.val := by
    apply exterior_smul_injective b (q+1) (hg.mul ht)
    change (g*t) • logNumeratorQuotient b q (g*t) (hg.mul ht) w' =
      (g*t) • (g • η + logNumeratorMap q g w.val)
    rw [logNumeratorQuotient_spec]
    change logNumeratorMap q (g*t) (g • w.val) = _
    rw [map_smul, logNumeratorMap_mul, ← logNumeratorQuotient_spec b q t ht w, smul_add, smul_add]
    simp only [η, smul_smul, mul_comm]
  apply Subtype.ext
  change nativeExteriorDerivative A q (g • w.val) - logNumeratorQuotient b q (g*t) (hg.mul ht) w' =
    g • (nativeExteriorDerivative A q w.val - η)
  rw [he, nativeExteriorDerivative_smul, smul_sub]
  abel

#print axioms logNumeratorAdditionalDivisor_differential

end
end Mumford.Cubic
