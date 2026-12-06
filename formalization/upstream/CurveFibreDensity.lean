import MumfordUpstream.CurveFibreCodimension
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Topology.NoetherianSpace

/-! A dense open in an integral Noetherian scheme remains dense on
all scalar fibres of a dominant curve morphism outside finitely many values. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open scoped Polynomial nonZeroDivisors

noncomputable section

/-- Any point of a nonzero principal closed subset of an integral
Noetherian affine scheme specializes from a point of coheight one
in that same subset. -/
theorem exists_coheight_one_specializing_in_principal_locus
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (a : R) (ha : a ≠ 0) (x : Spec (.of R))
    (hx : x ∈ PrimeSpectrum.zeroLocus ({a} : Set R)) :
    ∃ y : Spec (.of R), y ∈ PrimeSpectrum.zeroLocus ({a} : Set R) ∧
      y ⤳ x ∧ Order.coheight y = 1 := by
  let p : PrimeSpectrum R := x
  let J : Ideal R := Ideal.span {a}
  have hJP : J ≤ p.asIdeal := Ideal.span_le.mpr hx
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hJP
  let y : PrimeSpectrum R := ⟨q, hq.isPrime⟩
  have hy : y ∈ PrimeSpectrum.zeroLocus ({a} : Set R) :=
    (Ideal.span_le.mp hq.le : ({a} : Set R) ⊆ q)
  have hHeight : q.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J q hq)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha)).trans (Ideal.height_mono hq.le))
  exact ⟨y, hy, (PrimeSpectrum.le_iff_specializes y p).mp hqp,
    (idealHeight_eq_coheight (CommRingCat.of R) y).symm.trans hHeight⟩

/-- Every point in a scalar fibre of a dominant morphism from an
integral locally Noetherian scheme specializes from a point of
coheight one in the support of that fibre. -/
theorem exists_coheight_one_specializing_on_affine_line
    {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k[X])) [IsDominant f] (c : k) (x : X)
    (hx : f x ∈ Set.range (polynomialEvalPoint c)) :
    ∃ y : X, f y ∈ Set.range (polynomialEvalPoint c) ∧ y ⤳ x ∧ Order.coheight y = 1 := by
  let s := polynomialEvalPoint c
  let V := X.affineOpenCover
  let v := V.idx x
  obtain ⟨p, hp⟩ := V.covers x
  let R := V.X v
  let e : Spec R ⟶ X := V.f v
  have hp' : e p = x := hp
  let : Nonempty (Spec R) := ⟨p⟩
  let : IsOpenImmersion e := inferInstanceAs (IsOpenImmersion (V.f v))
  let : IsDominant e := isDominant_of_nonempty_open e
  let hDomain : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion e)
  let : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion e
  let : IsNoetherianRing Γ(Spec R, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top (Spec R)⟩
  let hNoeth : IsNoetherianRing R :=
    isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e ≫ f)
  have hDense : DenseRange (PrimeSpectrum.comap φ.hom) := by
    change DenseRange (Spec.map φ)
    rw [hφ]
    exact (e ≫ f).denseRange
  have hInj : Function.Injective φ.hom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_antisymm _ bot_le
    simpa only [nilradical_eq_zero, Ideal.zero_eq_bot] using
      (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).mp hDense
  have hRange : (e ≫ f) ⁻¹' Set.range s =
      PrimeSpectrum.zeroLocus ({φ.hom (Polynomial.X - Polynomial.C c)} : Set R) := by
    rw [← Scheme.Pullback.range_fst]
    have h := affine_curve_fibre_range φ.hom c
    change Set.range (pullback.fst (Spec.map φ) s) = _ at h
    rw [hφ] at h
    exact h
  have hNZ : φ.hom (Polynomial.X - Polynomial.C c) ≠ 0 := by
    intro h
    exact Polynomial.X_sub_C_ne_zero c (hInj (h.trans φ.hom.map_zero.symm))
  have hLoc : p ∈ PrimeSpectrum.zeroLocus ({φ.hom (Polynomial.X - Polynomial.C c)} : Set R) := by
    rw [← hRange]
    change f (e p) ∈ Set.range s
    rwa [hp']
  obtain ⟨q, hq, hsp, hco⟩ := @exists_coheight_one_specializing_in_principal_locus R inferInstance
    hDomain hNoeth _ hNZ p hLoc
  have hy : f (e q) ∈ Set.range s := by
    change q ∈ (e ≫ f) ⁻¹' Set.range s
    rwa [hRange]
  exact ⟨e q, hy, hp' ▸ hsp.map e.continuous,
    (coheight_eq_of_isOpenImmersion (x := q) e).trans hco⟩

/-- The coheight-one specialization in a scalar fibre is invariant
under passing from a polynomial chart to the original base. -/
theorem exists_coheight_one_specializing_on_polynomial_chart
    {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Y) [IsDominant f] (j : Spec (.of k[X]) ⟶ Y) [IsOpenImmersion j]
    (c : k) (x : X) (hx : f x ∈ Set.range (polynomialEvalPoint c ≫ j)) :
    ∃ y : X, f y ∈ Set.range (polynomialEvalPoint c ≫ j) ∧ y ⤳ x ∧ Order.coheight y = 1 := by
  let s := polynomialEvalPoint c
  let T := pullback f j
  let b : T ⟶ Spec (.of k[X]) := pullback.snd f j
  let a : T ⟶ X := pullback.fst f j
  obtain ⟨u, hu⟩ := hx
  have hu' : j (s u) = f x := hu
  have hxA : x ∈ Set.range a := by
    change x ∈ Set.range (pullback.fst f j)
    rw [Scheme.Pullback.range_fst]
    exact ⟨s u, hu'⟩
  obtain ⟨v, hv⟩ := hxA
  let : Nonempty T := ⟨v⟩
  let : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst f j))
  let : IsIntegral T := isIntegral_of_isOpenImmersion a
  let : IsLocallyNoetherian T := isLocallyNoetherian_of_isOpenImmersion a
  let : IsDominant a := isDominant_of_nonempty_open a
  have hab : b ≫ j = a ≫ f := pullback.condition.symm
  let : IsDominant (b ≫ j) := hab.symm ▸ inferInstance
  let : IsDominant b := IsDominant.of_comp_of_isOpenImmersion b j
  have hEq (z : T) : j (b z) = f (a z) := congrArg (fun h : T ⟶ Y => h z) hab
  have hvB : b v ∈ Set.range s := ⟨u, j.isOpenEmbedding.injective
    (hu'.trans ((congrArg f hv).symm.trans (hEq v).symm))⟩
  obtain ⟨w, hw, hsp, hco⟩ := exists_coheight_one_specializing_on_affine_line b c v hvB
  obtain ⟨t, ht⟩ := hw
  have hImage : f (a w) ∈ Set.range (s ≫ j) := ⟨t, (congrArg j ht).trans (hEq w)⟩
  exact ⟨a w, hImage, hv ▸ hsp.map a.continuous,
    (coheight_eq_of_isOpenImmersion (x := w) a).trans hco⟩

/-- The coheight-one points contained in a proper closed subset of an
integral Noetherian scheme form a finite set. -/
theorem finite_coheight_one_in_proper_closed
    {X : Scheme.{0}} [IsIntegral X] [NoetherianSpace X] {D : Set X}
    (hD : IsClosed D) (hProper : genericPoint X ∉ D) :
    ({x : X | x ∈ D ∧ Order.coheight x = 1} : Set X).Finite := by
  classical
  let : PartialOrder X := specializationOrder X
  obtain ⟨S, hS, hClosed, hIrr, hUnion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hD
  let z (C : S) : X := (hIrr C C.2).genericPoint
  let : Finite S := hS
  refine (Set.finite_range z).subset ?_
  rintro x ⟨hxD, hxCo⟩
  rw [hUnion] at hxD
  obtain ⟨C, hCS, hxC⟩ := Set.mem_sUnion.mp hxD
  let b : S := ⟨C, hCS⟩
  have hz : IsGenericPoint (z b) C :=
    (hIrr C hCS).isGenericPoint_genericPoint (hClosed C hCS)
  have hxz : x ≤ z b := Scheme.le_iff_specializes.mpr (hz.specializes hxC)
  have hzD : z b ∈ D := by
    rw [hUnion]
    exact Set.mem_sUnion_of_mem hz.mem hCS
  have hzTop : z b < (⊤ : X) := by
    apply lt_of_le_of_ne le_top
    intro h
    apply hProper
    change (⊤ : X) ∈ D
    exact h ▸ hzD
  have hzPos := Order.coheight_pos_of_lt_top hzTop
  refine ⟨b, ?_⟩
  by_contra hne
  have hfin : Order.coheight (z b) < ⊤ := (Order.coheight_anti hxz).trans_lt (by simp [hxCo])
  have hlt := Order.coheight_strictAnti (lt_of_le_of_ne hxz (Ne.symm hne)) hfin
  rw [hxCo, Order.lt_one_iff] at hlt
  exact (ne_of_gt hzPos) hlt

/-- The natural map on an actual fibre induced by a map of total spaces. -/
def fibreInclusion {X Y U S : Scheme.{0}} (f : X ⟶ Y) (i : U ⟶ X) (s : S ⟶ Y) :
    pullback (i ≫ f) s ⟶ pullback f s :=
  pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _) (by
    rw [Category.assoc]
    exact pullback.condition)

/-- The open-fibre image consists precisely of points whose image
in the total space belongs to the original open. -/
theorem range_fibreInclusion {X Y U S : Scheme.{0}} (f : X ⟶ Y) (i : U ⟶ X)
    (s : S ⟶ Y) :
    Set.range (fibreInclusion f i s) = (pullback.fst (C := Scheme) f s) ⁻¹' Set.range i := by
  let π := pullback.fst f s
  let w := pullbackRightPullbackFstIso f s i
  have hEq : fibreInclusion f i s = w.inv ≫ pullback.snd i π := by
    apply pullback.hom_ext
    · rw [show fibreInclusion f i s ≫ π = pullback.fst (i ≫ f) s ≫ i from pullback.lift_fst _ _ _]
      exact (pullbackRightPullbackFstIso_inv_snd_fst f s i).symm
    · rw [show fibreInclusion f i s ≫ pullback.snd f s = pullback.snd (i ≫ f) s from
        pullback.lift_snd _ _ _]
      exact (pullbackRightPullbackFstIso_inv_snd_snd f s i).symm
  rw [hEq]
  change Set.range ((pullback.snd i π : pullback i π ⟶ pullback f s) ∘ w.inv) = _
  rw [w.inv.surjective.range_comp]
  exact Scheme.Pullback.range_snd i π

private abbrev fieldSpecPoint (k : Type) [Field k] : Spec (.of k) :=
  (⊥ : PrimeSpectrum k)

private theorem polynomialEvalPoint_carrier_injective {k : Type} [Field k] :
    Function.Injective (fun c : k => polynomialEvalPoint c (fieldSpecPoint k)) := by
  intro a b h
  change PrimeSpectrum.comap (Polynomial.evalRingHom a) (⊥ : PrimeSpectrum k) =
    PrimeSpectrum.comap (Polynomial.evalRingHom b) (⊥ : PrimeSpectrum k) at h
  have hz : Polynomial.X - Polynomial.C a ∈
      (PrimeSpectrum.comap (Polynomial.evalRingHom a) (⊥ : PrimeSpectrum k)).asIdeal := by
    change Polynomial.eval a (Polynomial.X - Polynomial.C a) ∈ (⊥ : Ideal k)
    simp
  rw [h] at hz
  change Polynomial.eval b (Polynomial.X - Polynomial.C a) ∈ (⊥ : Ideal k) at hz
  simpa [sub_eq_zero, eq_comm] using hz

/-- Over a polynomial chart of the base, a dense open in an integral
Noetherian total scheme remains dense in each scalar fibre outside a finite set. -/
theorem cofinite_dense_open_in_fibre
    {k : Type} [Field k] {X Y U : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Y) [IsDominant f] (i : U ⟶ X) [IsOpenImmersion i] (hDense : DenseRange i)
    (j : Spec (.of k[X]) ⟶ Y) [IsOpenImmersion j] :
    ∃ bad : Set k, bad.Finite ∧ ∀ c ∉ bad,
      DenseRange (fibreInclusion f i (polynomialEvalPoint c ≫ j)) := by
  let D : Set X := (Set.range i)ᶜ
  have hClosed : IsClosed D := i.isOpenEmbedding.isOpen_range.isClosed_compl
  have hGeneric : genericPoint X ∉ D := by
    have hR : (Set.range i).Nonempty := (show Dense (Set.range i) from hDense).nonempty
    have h := (genericPoint_spec X).mem_open_set_iff i.isOpenEmbedding.isOpen_range
    obtain ⟨y, hy⟩ := hR
    exact not_not_intro (h.mpr ⟨y, Set.mem_univ y, hy⟩)
  let E : Set X := {x | x ∈ D ∧ Order.coheight x = 1}
  have hFinite : E.Finite := finite_coheight_one_in_proper_closed hClosed hGeneric
  let param (c : k) := j (polynomialEvalPoint c (fieldSpecPoint k))
  have hInj : Function.Injective param :=
    j.isOpenEmbedding.injective.comp polynomialEvalPoint_carrier_injective
  let bad : Set k := param ⁻¹' (f '' E)
  refine ⟨bad, (hFinite.image f).preimage hInj.injOn, fun c hc => ?_⟩
  let s := polynomialEvalPoint c ≫ j
  let π := pullback.fst f s
  have hsRange : Set.range s = {param c} := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      have ht : t = fieldSpecPoint k := Subsingleton.elim (α := PrimeSpectrum k) t _
      rw [ht]
      rfl
    · rintro rfl
      exact Set.mem_range_self (fieldSpecPoint k)
  let : IsClosedImmersion (polynomialEvalPoint c) := polynomialEvalPoint_isClosedImmersion c
  let : IsImmersion s := inferInstanceAs (IsImmersion (polynomialEvalPoint c ≫ j))
  let : IsImmersion π := inferInstanceAs (IsImmersion (pullback.fst f s))
  intro x
  have hx : f (π x) ∈ Set.range s := by
    change π x ∈ f ⁻¹' Set.range s
    rw [← Scheme.Pullback.range_fst f s]
    exact Set.mem_range_self x
  obtain ⟨y, hy, hsp, hco⟩ := exists_coheight_one_specializing_on_polynomial_chart f j c (π x) hx
  have hyOpen : y ∈ Set.range i := by
    by_contra hn
    apply hc
    change param c ∈ f '' E
    rw [hsRange, Set.mem_singleton_iff] at hy
    exact ⟨y, ⟨hn, hco⟩, hy⟩
  have hyFibre : y ∈ Set.range π := by
    change y ∈ Set.range (pullback.fst f s)
    rw [Scheme.Pullback.range_fst]
    exact hy
  obtain ⟨w, hw⟩ := hyFibre
  have hwOpen : w ∈ Set.range (fibreInclusion f i s) := by
    rw [range_fibreInclusion]
    change π w ∈ Set.range i
    rwa [hw]
  have hsp' : π w ⤳ π x := by rwa [hw]
  have hspFibre : w ⤳ x := π.isEmbedding.isInducing.specializes_iff.mp hsp'
  exact (closure_mono (Set.singleton_subset_iff.mpr hwOpen)) hspFibre.mem_closure

#print axioms cofinite_dense_open_in_fibre

end

end MumfordUpstream.PrincipalCurveFibre
