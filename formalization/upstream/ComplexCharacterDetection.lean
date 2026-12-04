import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-! A reduced affine complex scheme of finite type is detected by its
actual complex-valued characters. -/

namespace MumfordUpstream.ComplexCharacterDetection

theorem isUnit_of_all_algebraHom_nonzero {K A : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (x : A) (h : ∀ χ : A →ₐ[K] K, χ x ≠ 0) : IsUnit x := by
  have hx : Ideal.span {x} = (⊤ : Ideal A) := by
    by_contra hn
    obtain ⟨I, hI, hi⟩ := Ideal.exists_le_maximal _ hn
    let : I.IsMaximal := hI
    let : Field (A ⧸ I) := Ideal.Quotient.field I
    let : Module.Finite K (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing K _
    let φ : (A ⧸ I) →ₐ[K] K := IsAlgClosed.lift
    apply h (φ.comp (Ideal.Quotient.mkₐ K I))
    change φ (Ideal.Quotient.mk I x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hi (Ideal.subset_span (by simp))), map_zero]
  exact Ideal.span_singleton_eq_top.mp hx

theorem eq_zero_of_all_algebraHom {K A : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [IsReduced A]
    (x : A) (h : ∀ χ : A →ₐ[K] K, χ x = 0) : x = 0 := by
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  have hx : x ∈ (⊥ : Ideal A).jacobson := by
    apply Ideal.mem_sInf.mpr
    intro I hI
    let : I.IsMaximal := hI.2
    let : Field (A ⧸ I) := Ideal.Quotient.field I
    let : Module.Finite K (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing K _
    let φ : (A ⧸ I) →ₐ[K] K := IsAlgClosed.lift
    have hφ : φ (Ideal.Quotient.mk I x) = 0 := h (φ.comp (Ideal.Quotient.mkₐ K I))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (φ.injective (hφ.trans φ.map_zero.symm))
  rw [← Ideal.radical_eq_jacobson, Ideal.radical_bot_of_isReduced] at hx
  exact Ideal.mem_bot.mp hx

#print axioms eq_zero_of_all_algebraHom
#print axioms isUnit_of_all_algebraHom_nonzero

end MumfordUpstream.ComplexCharacterDetection
