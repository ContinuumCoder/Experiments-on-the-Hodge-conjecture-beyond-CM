import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.MvPolynomial.Basic

/-! A coordinate monomial on an open chart detects the closure of the
complement of a boundary divisor. -/

namespace MumfordUpstream

open Set TopologicalSpace

theorem mem_closure_boundaryMonomial_of_open_chart
    {k B F σ ι : Type*} [CommRing k] [IsDomain k] [CommRing B] [Field F]
    [Fintype ι] (v : MvPolynomial σ k →+* B) (y : B →+* F)
    (x : ι → B) (d : ι → ℕ) (axis : {i // y (x i) = 0} → σ)
    (hAxis : ∀ i, v (MvPolynomial.X (axis i)) = x i)
    (hOpen : IsOpenMap (PrimeSpectrum.comap v)) :
    PrimeSpectrum.comap y ⟨⊥, Ideal.isPrime_bot⟩ ∈
      closure (PrimeSpectrum.basicOpen (∏ i, x i ^ d i) : Set (PrimeSpectrum B)) := by
  classical
  let r : MvPolynomial σ k := ∏ i : {i // y (x i) = 0}, MvPolynomial.X (axis i) ^ d i
  let a : B := ∏ i : {i // y (x i) ≠ 0}, x i ^ d i
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (MvPolynomial.X_ne_zero (axis i))
  have ha : y a ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (map_pow y _ _).symm ▸ pow_ne_zero _ i.property
  have hm : v r * a = ∏ i, x i ^ d i := by
    dsimp only [r, a]
    simp only [map_prod, map_pow, hAxis]
    exact Fintype.prod_subtype_mul_prod_subtype (fun i => y (x i) = 0) (fun i => x i ^ d i)
  let p : PrimeSpectrum B := PrimeSpectrum.comap y ⟨⊥, Ideal.isPrime_bot⟩
  let U := PrimeSpectrum.basicOpen a
  have hp : p ∈ U := by
    change a ∉ (⊥ : Ideal F).comap y
    exact fun h => ha (Ideal.mem_bot.mp h)
  let V := PrimeSpectrum.basicOpen r
  have hV : Dense (V : Set (PrimeSpectrum (MvPolynomial σ k))) :=
    V.isOpen.dense ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h => hr (Ideal.mem_bot.mp h)⟩
  have hDense : Dense (PrimeSpectrum.comap v ⁻¹' (V : Set (PrimeSpectrum (MvPolynomial σ k)))) :=
    hV.preimage hOpen
  change p ∈ closure _
  rw [mem_closure_iff]
  intro W hW hpW
  obtain ⟨z,⟨hzU,hzW⟩,hzD⟩ := hDense.inter_open_nonempty (U ∩ W) (U.isOpen.inter hW)
    ⟨p,hp,hpW⟩
  refine ⟨z,hzW,?_⟩
  change z ∈ PrimeSpectrum.basicOpen _
  rw [← hm,PrimeSpectrum.basicOpen_mul]
  exact ⟨hzD,hzU⟩

#print axioms mem_closure_boundaryMonomial_of_open_chart

end MumfordUpstream
