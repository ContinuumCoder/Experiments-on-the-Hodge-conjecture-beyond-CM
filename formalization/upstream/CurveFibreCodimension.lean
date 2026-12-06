import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The generic point of an integral fibre over a scalar point of a curve
has codimension one, calculated on a polynomial chart of the base. -/

namespace MumfordUpstream.PrincipalCurveFibre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Polynomial nonZeroDivisors

noncomputable section

/-- A closed integral subscheme with the support of a nonzero principal
divisor has a generic point of codimension one in the ambient affine scheme. -/
theorem coheight_generic_of_principal_closed_image
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {Z : Scheme.{0}} [IsIntegral Z] (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (a : R) (ha : a ≠ 0)
    (hImage : Set.range i = PrimeSpectrum.zeroLocus ({a} : Set R)) :
    coheight (i (genericPoint Z)) = 1 := by
  let p : PrimeSpectrum R := i (genericPoint Z)
  have hClosure : closure ({p} : Set (PrimeSpectrum R)) = Set.range i := by
    change closure ({i (genericPoint Z)} : Set (Spec (.of R))) = Set.range i
    rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq, genericPoint_closure,
      Set.image_univ]
  let J : Ideal R := Ideal.span {a}
  have hLocus : PrimeSpectrum.zeroLocus (J : Set R) = PrimeSpectrum.zeroLocus ({a} : Set R) :=
    PrimeSpectrum.zeroLocus_span _
  have hRad : J.radical = p.asIdeal := by
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hLocus, ← hImage, ← hClosure,
      PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton]
  have hMin : p.asIdeal ∈ J.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hRad, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hHeight : p.asIdeal.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J p.asIdeal hMin)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha)).trans (Ideal.height_mono hMin.le))
  exact (idealHeight_eq_coheight (CommRingCat.of R) (i (genericPoint Z))).symm.trans hHeight

abbrev polynomialEvalPoint {k : Type} [CommRing k] (c : k) :
    Spec (.of k) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))

theorem polynomialEvalPoint_isClosedImmersion {k : Type} [CommRing k] (c : k) :
    IsClosedImmersion (polynomialEvalPoint c) :=
  IsClosedImmersion.spec_of_surjective _ fun t => ⟨Polynomial.C t, Polynomial.eval_C⟩

/-- The support of the actual affine scheme-theoretic fibre is the zero
locus of the pulled-back coordinate equation. -/
theorem affine_curve_fibre_range
    {k R : Type} [CommRing k] [CommRing R] (φ : k[X] →+* R) (c : k) :
    Set.range (pullback.fst (Spec.map (CommRingCat.ofHom φ)) (polynomialEvalPoint c)) =
      PrimeSpectrum.zeroLocus ({φ (Polynomial.X - Polynomial.C c)} : Set R) := by
  have hSurj : Function.Surjective (Polynomial.evalRingHom c) :=
    fun t => ⟨Polynomial.C t, Polynomial.eval_C⟩
  have hPoint : Set.range (polynomialEvalPoint c) =
      PrimeSpectrum.zeroLocus ({Polynomial.X - Polynomial.C c} : Set k[X]) := by
    change Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom c)) = _
    rw [range_comap_of_surjective _ _ hSurj, Polynomial.ker_evalRingHom,
      PrimeSpectrum.zeroLocus_span]
  rw [Scheme.Pullback.range_fst, hPoint]
  change PrimeSpectrum.comap φ ⁻¹' PrimeSpectrum.zeroLocus _ = _
  rw [PrimeSpectrum.preimage_comap_zeroLocus, Set.image_singleton]

/-- A nonempty open subscheme of an integral scheme is dense. -/
lemma isDominant_of_nonempty_open {X Y : Scheme.{0}} [IsIntegral Y] [Nonempty X]
    (f : X ⟶ Y) [IsOpenImmersion f] : IsDominant f :=
  ⟨(f.isOpenEmbedding.isOpen_range).dense (Set.range_nonempty f)⟩

/-- An integral fibre over a scalar point of the affine line has
codimension one at its actual generic image point. -/
theorem coheight_generic_of_integral_curve_fibre
    {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k[X])) [IsDominant f] (c : k)
    [IsIntegral (pullback (C := Scheme) f (polynomialEvalPoint c))] :
    Order.coheight ((pullback.fst (C := Scheme) f (polynomialEvalPoint c))
      (genericPoint (pullback (C := Scheme) f (polynomialEvalPoint c)))) = 1 := by
  let s := polynomialEvalPoint c
  let Z := pullback f s
  let i : Z ⟶ X := pullback.fst f s
  let x := i (genericPoint Z)
  let V := X.affineOpenCover
  let v := V.idx x
  obtain ⟨y, hy⟩ := V.covers x
  let R := V.X v
  let e : Spec R ⟶ X := V.f v
  have hy' : e y = x := hy
  let : Nonempty (Spec R) := ⟨y⟩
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
      ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).mp hDense)
  let P := pullback (e ≫ f) s
  let a : P ⟶ Spec R := pullback.fst (e ≫ f) s
  let w : pullback e i ≅ P := pullbackRightPullbackFstIso f s e
  let b : P ⟶ Z := w.inv ≫ pullback.snd e i
  let : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (w.inv ≫ pullback.snd e i))
  have hb : genericPoint Z ∈ Set.range (pullback.snd e i) := by
    rw [Scheme.Pullback.range_snd]
    exact ⟨y, hy'⟩
  obtain ⟨z, hz⟩ := hb
  let : Nonempty P := ⟨w.hom z⟩
  let : IsIntegral P := isIntegral_of_isOpenImmersion b
  let : IsClosedImmersion s := polynomialEvalPoint_isClosedImmersion c
  let haClosed : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst (e ≫ f) s))
  have hRange : Set.range a = PrimeSpectrum.zeroLocus
      ({φ.hom (Polynomial.X - Polynomial.C c)} : Set R) := by
    have h := affine_curve_fibre_range φ.hom c
    change Set.range (pullback.fst (Spec.map φ) s) = _ at h
    rw [hφ] at h
    exact h
  have hNZ : φ.hom (Polynomial.X - Polynomial.C c) ≠ 0 := by
    intro h
    exact Polynomial.X_sub_C_ne_zero c (hInj (h.trans φ.hom.map_zero.symm))
  have hOne := @coheight_generic_of_principal_closed_image R inferInstance hDomain hNoeth
    P inferInstance a haClosed _ hNZ hRange
  have hTriangle : b ≫ i = a ≫ e := pullbackRightPullbackFstIso_inv_snd_fst f s e
  have hAt : e (a (genericPoint P)) = x := by
    change (a ≫ e) (genericPoint P) = i (genericPoint Z)
    rw [← hTriangle]
    change i (b (genericPoint P)) = i (genericPoint Z)
    rw [genericPoint_eq_of_isOpenImmersion]
  change Order.coheight x = 1
  rw [← hAt]
  exact (coheight_eq_of_isOpenImmersion (x := a (genericPoint P)) e).trans hOne

/-- A polynomial chart in the base suffices to prove codimension one
for the generic point of the original integral scheme-theoretic fibre. -/
theorem coheight_generic_of_integral_fibre_on_polynomial_chart
    {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Y) [IsDominant f] (j : Spec (.of k[X]) ⟶ Y) [IsOpenImmersion j] (c : k)
    [IsIntegral (pullback f (polynomialEvalPoint c ≫ j))] :
    Order.coheight ((pullback.fst (C := Scheme) f (polynomialEvalPoint c ≫ j))
      (genericPoint (pullback (C := Scheme) f (polynomialEvalPoint c ≫ j)))) = 1 := by
  let s := polynomialEvalPoint c
  let T := pullback f j
  let b : T ⟶ Spec (.of k[X]) := pullback.snd f j
  let a : T ⟶ X := pullback.fst f j
  let P := pullback b s
  let Z := pullback f (s ≫ j)
  let i : Z ⟶ X := pullback.fst f (s ≫ j)
  let w : P ≅ Z := pullbackLeftPullbackSndIso f j s
  let π : P ⟶ T := pullback.fst b s
  let : IsIntegral P := IsIntegral.of_isIso w.inv
  let : Nonempty T := ⟨π (genericPoint P)⟩
  let : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst f j))
  let : IsIntegral T := isIntegral_of_isOpenImmersion a
  let : IsLocallyNoetherian T := isLocallyNoetherian_of_isOpenImmersion a
  let : IsDominant a := isDominant_of_nonempty_open a
  have hab : b ≫ j = a ≫ f := pullback.condition.symm
  let : IsDominant (b ≫ j) := hab.symm ▸ (inferInstance : IsDominant (a ≫ f))
  let : IsDominant b := IsDominant.of_comp_of_isOpenImmersion b j
  have hπ : Order.coheight (π (genericPoint P)) = 1 :=
    coheight_generic_of_integral_curve_fibre b c
  have hw : w.hom ≫ i = π ≫ a := pullbackLeftPullbackSndIso_hom_fst f j s
  have hAt : i (genericPoint Z) = a (π (genericPoint P)) := by
    rw [← genericPoint_eq_of_isOpenImmersion w.hom]
    change (w.hom ≫ i) (genericPoint P) = (π ≫ a) (genericPoint P)
    rw [hw]
  change Order.coheight (i (genericPoint Z)) = 1
  rw [hAt]
  exact (coheight_eq_of_isOpenImmersion (x := π (genericPoint P)) a).trans hπ

#print axioms coheight_generic_of_integral_fibre_on_polynomial_chart

end

end MumfordUpstream.PrincipalCurveFibre
