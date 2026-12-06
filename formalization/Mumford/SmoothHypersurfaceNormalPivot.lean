import Mumford.CubicHypersurfaceZariskiFrame
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Cotangent

/-! A regular principal smooth hypersurface admits a normal pivot near
every point of the hypersurface. -/

namespace Mumford.Cubic

open Module KaehlerDifferential TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem exists_normalPivot_of_smoothQuotient {K A ι : Type} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FormallySmooth K A] [Fintype ι]
    (b : Basis ι A Ω[A⁄K]) (g : A) (hg : IsRegular g)
    [Algebra.FormallySmooth K (hypersurfaceRing g)]
    (q : PrimeSpectrum A) (hq : g ∈ q.asIdeal) :
    ∃ i : ι, b.coord i (D K A g) ∉ q.asIdeal := by
  classical
  let B := hypersurfaceRing g
  let I := RingHom.ker (algebraMap A B)
  have hI : I = Ideal.span {g} := Ideal.mk_ker
  let x : I := ⟨g,hI.symm ▸ Ideal.mem_span_singleton_self g⟩
  have hIq : I ≤ q.asIdeal := by
    rw [hI,Ideal.span_le,Set.singleton_subset_iff]
    exact hq
  let m : A →ₗ[A] I := (LinearMap.mulRight A g).codRestrict I
    (fun a => I.mul_mem_left a x.property)
  let e : A ≃ₗ[A] I := LinearEquiv.ofBijective m ⟨fun a b h => hg.right (congrArg Subtype.val h), by
    rintro ⟨z,hz⟩
    rw [hI, Ideal.mem_span_singleton] at hz
    obtain ⟨a,ha⟩ := hz
    exact ⟨a,Subtype.ext (show a*g = z from (mul_comm a g).trans ha.symm)⟩⟩
  let r := q.asIdeal
  let f : I →ₗ[A] A ⧸ r := (Submodule.mkQ r).comp e.symm.toLinearMap
  have hf : I • ⊤ ≤ LinearMap.ker f := by
    refine Submodule.smul_le.mpr ?_
    intro a ha w _
    rw [LinearMap.mem_ker,map_smul]
    change Ideal.Quotient.mk r a * f w = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIq ha),zero_mul]
  let d : I.Cotangent →ₗ[A] A ⧸ r := Submodule.liftQ (I • ⊤) f hf
  obtain ⟨l,hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := K) (P := A) (A := B)
    Ideal.Quotient.mk_surjective).mp (show Algebra.FormallySmooth K B from inferInstance)
  let α : Ω[A⁄K] →ₗ[A] A ⧸ r := d.comp (l.comp (TensorProduct.mk A B Ω[A⁄K] 1))
  have h₁ : α (D K A g) = 1 := by
    change d (l (1 ⊗ₜ[A] D K A g)) = 1
    rw [← KaehlerDifferential.kerCotangentToTensor_toCotangent K A B x]
    change d ((l.comp (kerCotangentToTensor K A B)) (I.toCotangent x)) = 1
    rw [hl,LinearMap.id_apply]
    change Ideal.Quotient.mk r (e.symm x) = 1
    have hx : e 1 = x := Subtype.ext (one_mul g)
    rw [← hx,e.symm_apply_apply,map_one]
  by_contra! h
  have hz : α (D K A g) = 0 := by
    rw [← b.sum_repr (D K A g),map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    change Ideal.Quotient.mk r (b.repr (D K A g) i) * α (b i) = 0
    have hi : b.repr (D K A g) i ∈ r := h i
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hi,zero_mul]
  let : r.IsPrime := q.isPrime
  exact one_ne_zero (h₁.symm.trans hz)

#print axioms exists_normalPivot_of_smoothQuotient

end
end Mumford.Cubic
