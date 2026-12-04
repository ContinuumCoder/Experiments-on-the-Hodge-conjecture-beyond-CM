import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! A regular principal ideal descends along a faithfully flat extension
with local target. This is the local algebra for descending a Cartier equation. -/

namespace Mumford

theorem isRegular_algebraMap_of_flat
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    {a : A} (ha : IsRegular a) : IsRegular (algebraMap A B a) := by
  have h := Module.Flat.isSMulRegular_of_isRegular (M := B) ha
  have h' : Function.Injective (fun v : B => algebraMap A B a * v) := by
    simpa only [IsSMulRegular, Algebra.smul_def] using h
  exact ⟨h', fun x y e => h' (by simpa only [mul_comm] using e)⟩

theorem regularPrincipalIdeal_of_faithfullyFlat
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing B] [Module.FaithfullyFlat A B]
    (I : Ideal A) (t : B) (ht : IsRegular t)
    (hI : I.map (algebraMap A B) = Ideal.span {t}) :
    ∃ a : A, IsRegular a ∧ I = Ideal.span {a} := by
  let m := IsLocalRing.maximalIdeal B
  have hex : ∃ a ∈ I, ∃ c : B, IsUnit c ∧ algebraMap A B a = t * c := by
    by_contra! h
    have hle : I.map (algebraMap A B) ≤ Ideal.span {t} * m := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      have hx : algebraMap A B a ∈ Ideal.span {t} := hI ▸ Ideal.mem_map_of_mem _ ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
      have hc' : algebraMap A B a = t * c := hc.symm.trans (mul_comm _ _)
      have hn : ¬ IsUnit c := fun hunit => h a ha c hunit hc'
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨c, (IsLocalRing.mem_maximalIdeal c).mpr (mem_nonunits_iff.mpr hn), hc'.symm⟩
    have htm : t ∈ Ideal.span {t} * m :=
      hle (hI.symm ▸ Ideal.subset_span (Set.mem_singleton t))
    obtain ⟨c, hc, he⟩ := Ideal.mem_span_singleton_mul.mp htm
    have hc1 : c = 1 := ht.left (he.trans (mul_one t).symm)
    have hm₁ : (1 : B) ∈ IsLocalRing.maximalIdeal B := hc1 ▸ hc
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal 1).mp hm₁)) isUnit_one
  obtain ⟨a, _, c, hunit, ha⟩ := hex
  have hR : IsRegular (algebraMap A B a) := ha.symm ▸ ht.mul hunit.isRegular
  refine ⟨a, ?_, ?_⟩
  · have hinj := FaithfulSMul.algebraMap_injective A B
    constructor
    · intro x y hxy
      apply hinj
      apply hR.left
      simpa only [← map_mul] using congrArg (algebraMap A B) hxy
    · intro x y hxy
      apply hinj
      apply hR.right
      simpa only [← map_mul] using congrArg (algebraMap A B) hxy
  · apply Ideal.map_injective_of_faithfullyFlat (A := A) (B := B)
    rw [hI, Ideal.map_span, Set.image_singleton, ha, Ideal.span_singleton_mul_right_unit hunit]

/-- A regular equation on a flat affine chart descends to the local
ring at the image of each prime of that chart. -/
theorem regularPrincipalIdeal_atPrime_of_flat
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (I : Ideal A) (t : B) (ht : IsRegular t)
    (hI : I.map (algebraMap A B) = Ideal.span {t})
    (q : Ideal B) [q.IsPrime] (p : Ideal A) [p.IsPrime] [q.LiesOver p] :
    ∃ a : Localization.AtPrime p,
      IsRegular a ∧ I.map (algebraMap A (Localization.AtPrime p)) = Ideal.span {a} := by
  let Aₚ := Localization.AtPrime p
  let Bq := Localization.AtPrime q
  let : Algebra Aₚ Bq := Localization.AtPrime.algebraOfLiesOver p q
  let : Module.FaithfullyFlat Aₚ Bq := inferInstanceAs (Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q))
  have hmap :
      (I.map (algebraMap A Aₚ)).map (algebraMap Aₚ Bq) =
        Ideal.span {algebraMap B Bq t} := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A Aₚ Bq,
      IsScalarTower.algebraMap_eq A B Bq, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton]
  exact regularPrincipalIdeal_of_faithfullyFlat _ _ (isRegular_algebraMap_of_flat ht) hmap

/-- For a finitely generated ideal in a domain, a regular principal
stalk gives a regular principal equation on a principal neighbourhood. -/
theorem regularPrincipalIdeal_exists_neighbourhood
    {A : Type*} [CommRing A] [IsDomain A] (I : Ideal A) (hI : I.FG)
    (p : Ideal A) [p.IsPrime] (z : Localization.AtPrime p) (hz : IsRegular z)
    (h : I.map (algebraMap A (Localization.AtPrime p)) = Ideal.span {z}) :
    ∃ (d : A), d ∉ p ∧ ∃ a : A, a ≠ 0 ∧
      I.map (algebraMap A (Localization.Away d)) = Ideal.span {algebraMap A (Localization.Away d) a} := by
  classical
  let Ap := Localization.AtPrime p
  let g := algebraMap A Ap
  have hmem : z ∈ I.map g := h.symm ▸ Ideal.subset_span (Set.mem_singleton z)
  obtain ⟨⟨a, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl Ap).mp hmem
  let hunit := IsLocalization.map_units Ap s
  have ha : g a ≠ 0 := by
    rw [← hs]
    exact mul_ne_zero hz.ne_zero hunit.ne_zero
  have hm : I.map g = (Ideal.span {a.val}).map g := by
    rw [h, Ideal.map_span, Set.image_singleton, ← hs, Ideal.span_singleton_mul_right_unit hunit]
  obtain ⟨F, hfinite, hF⟩ := Submodule.fg_def.mp hI
  let : Fintype F := hfinite.fintype
  have hex (x : F) : ∃ s : p.primeCompl, (s : A) * x.val ∈ Ideal.span {a.val} := by
    have hx : x.val ∈ I := hF ▸ Submodule.subset_span x.property
    have hx' : g x.val ∈ (Ideal.span {a.val}).map g := hm ▸ Ideal.mem_map_of_mem g hx
    have hh : IsLocalization.mk' Ap x.val (1 : p.primeCompl) ∈ (Ideal.span {a.val}).map g := by
      simpa only [IsLocalization.mk'_one] using hx'
    obtain ⟨s, hs, hs'⟩ := (IsLocalization.mk'_mem_map_algebraMap_iff
      p.primeCompl Ap (Ideal.span {a.val}) x.val 1).mp hh
    exact ⟨⟨s, hs⟩, hs'⟩
  choose s hs using hex
  let d : p.primeCompl := ∏ x : F, s x
  let L := Localization.Away d.val
  let f := algebraMap A L
  have hu (x : F) : IsUnit (f (s x)) := by
    apply IsLocalization.Away.isUnit_of_dvd d.val
    simpa only [d, SubmonoidClass.coe_finsetProd] using
      (Finset.dvd_prod_of_mem (f := fun x : F => (s x : A)) (Finset.mem_univ x))
  refine ⟨d.val, d.property, a.val, ?_, le_antisymm ?_ ?_⟩
  · intro h₀
    exact ha (by simp [h₀])
  · have hIF : I.map f = Ideal.span (f '' F) :=
      (congrArg (Ideal.map f) (show Ideal.span F = I from hF)).symm.trans (Ideal.map_span _ _)
    rw [hIF]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    let u : F := ⟨x,hx⟩
    have hx' := Ideal.mem_map_of_mem f (hs u)
    rw [map_mul] at hx'
    rw [Ideal.map_span, Set.image_singleton] at hx'
    exact (Ideal.unit_mul_mem_iff_mem _ (hu u)).mp hx'
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem f a.property)

#print axioms regularPrincipalIdeal_of_faithfullyFlat
#print axioms regularPrincipalIdeal_atPrime_of_flat
#print axioms regularPrincipalIdeal_exists_neighbourhood

end Mumford
