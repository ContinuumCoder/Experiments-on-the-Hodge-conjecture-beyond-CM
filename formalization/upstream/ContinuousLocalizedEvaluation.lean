import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Algebra.MvPolynomial.Eval

/-! Evaluation of a polynomial or a localized regular function varies continuously with its coordinates. -/

namespace MumfordUpstream

noncomputable section

variable {T K R : Type} [TopologicalSpace T] [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
variable [CommRing R]

theorem continuous_awayEvaluation (d : R) (φ : T → R →+* K) (hd : ∀ q, IsUnit (φ q d))
    (h : ∀ a, Continuous (fun q => φ q a)) (x : Localization.Away d) :
    Continuous (fun q => IsLocalization.Away.lift (S := Localization.Away d) d (hd q) x) := by
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (Submonoid.powers d) x
  have hB (q : T) : (φ q (b : R)) ≠ 0 := by
    obtain ⟨n,hn⟩ := b.property
    rw [← hn,map_pow]
    exact pow_ne_zero _ (isUnit_iff_ne_zero.mp (hd q))
  have hF (q : T) : IsLocalization.Away.lift (S := Localization.Away d) d (hd q) x = φ q a / φ q (b : R) := by
    let f := IsLocalization.Away.lift (S := Localization.Away d) d (hd q)
    apply (eq_div_iff (hB q)).mpr
    have hf := congrArg f hab
    rw [map_mul,IsLocalization.Away.lift_eq,IsLocalization.Away.lift_eq] at hf
    exact hf
  simp only [hF]
  exact (h a).div (h b) hB

theorem continuous_multivariateEvaluation {ι : Type} (c : R →+* K) (u : ι → T → K)
    (hu : ∀ i, Continuous (u i)) (p : MvPolynomial ι R) :
    Continuous (fun q => MvPolynomial.eval₂Hom c (fun i => u i q) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval₂Hom_C] using (continuous_const : Continuous (fun _ : T => c a))
  | add p q hp hq =>
    have he : (fun t => MvPolynomial.eval₂Hom c (fun i => u i t) (p + q)) =
        (fun t => MvPolynomial.eval₂Hom c (fun i => u i t) p) +
        (fun t => MvPolynomial.eval₂Hom c (fun i => u i t) q) :=
      funext fun t => map_add (MvPolynomial.eval₂Hom c (fun i => u i t)) p q
    rw [he]
    exact hp.add hq
  | mul_X p i hp =>
    have he : (fun t => MvPolynomial.eval₂Hom c (fun j => u j t) (p * MvPolynomial.X i)) =
        (fun t => MvPolynomial.eval₂Hom c (fun j => u j t) p) * u i := by
      funext t
      change MvPolynomial.eval₂Hom c (fun j => u j t) (p * MvPolynomial.X i) =
        MvPolynomial.eval₂Hom c (fun j => u j t) p * u i t
      rw [map_mul,MvPolynomial.eval₂Hom_X']
    rw [he]
    exact hp.mul (hu i)

#print axioms continuous_awayEvaluation
#print axioms continuous_multivariateEvaluation

end
end MumfordUpstream
