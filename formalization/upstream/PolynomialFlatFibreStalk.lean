import MumfordUpstream.PolynomialFibrePrincipalOpen
import MumfordUpstream.PrincipalFibreMultiplicity
import OAI.AlgebraicGeometry.Divisors.LineBundles.Closed.ImmersionStalkKernel
import OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Closed.StalkPrime
import OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Flat.AffineParameter

/-! Local equations and support of the scheme-theoretic fibre of a flat
closed family over the affine line. -/

namespace MumfordUpstream.PolynomialFlatFibreStalk

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace Order
open MumfordUpstream.PolynomialFibrePrincipalOpen
open OAI.AlgebraicGeometry.Divisors.LineBundles.Closed.ImmersionStalkKernel.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.FiberFundamentalCycle.BundleCycles
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Line := Spec (.of ℂ[X])

theorem germ_eq_global {Z : Scheme} (f : Z ⟶ Line) (z : Z) (c : ℂ) :
    Affine.ParameterFiber.germ ℂ f z c =
      Z.presheaf.germ ⊤ z trivial (f.appTop (equation c)) := by
  exact f.germ_stalkMap_apply ⊤ z trivial (equation c)

theorem fibre_stalk_kernel {Z T : Scheme} {f : Z ⟶ Line} {i : T ⟶ Z}
    {b : T ⟶ Spec (.of ℂ)} {c : ℂ} (h : IsPullback i b f (evalPoint c)) (x : T) :
    RingHom.ker (i.stalkMap x).hom =
      Ideal.span {Affine.ParameterFiber.germ ℂ f (i x) c} := by
  let : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  let : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (i x))
  have hk := fibre_kernel_on_affine h ⟨U, hU⟩
  rw [closedImmersion_principal_stalk_kernel i U hU x hx _ hk,
    TopCat.Presheaf.germ_res_apply, germ_eq_global]

def fibre_stalk_equiv {Z T : Scheme} {f : Z ⟶ Line} {i : T ⟶ Z}
    {b : T ⟶ Spec (.of ℂ)} {c : ℂ} (h : IsPullback i b f (evalPoint c)) (x : T) :
    (Z.presheaf.stalk (i x) ⧸ Ideal.span {Affine.ParameterFiber.germ ℂ f (i x) c}) ≃+*
      T.presheaf.stalk x := by
  let : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  let : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  exact (Ideal.quotEquivOfEq (fibre_stalk_kernel h x).symm).trans
    (RingHom.quotientKerEquivOfSurjective (i.stalkMap_surjective x))

variable {Z Y : Scheme} (j : Y ⟶ Z) [IsClosedImmersion j] (y : Y)

theorem mem_support_iff
    (q : PrimeSpectrum (Z.presheaf.stalk (j y))) :
    letI := (j.stalkMap y).hom.toAlgebra
    q ∈ Module.support (Z.presheaf.stalk (j y)) (Y.presheaf.stalk y) ↔
      Z.fromSpecStalk (j y) q ∈ Set.range j := by
  let : Algebra (Z.presheaf.stalk (j y)) (Y.presheaf.stalk y) := (j.stalkMap y).hom.toAlgebra
  rw [Module.support_of_algebra]
  change RingHom.ker (j.stalkMap y).hom ≤ q.asIdeal ↔ _
  constructor
  · intro hq
    exact ⟨_, Closed.StalkPrime.image j y q hq⟩
  · rintro ⟨w, hw⟩
    have hmem : Z.fromSpecStalk (j y) q ∈ Set.range (Z.fromSpecStalk (j y)) := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem
    have hspecial : w ∈ Set.range (Y.fromSpecStalk y) := by
      rw [Scheme.range_fromSpecStalk]
      exact j.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp (hw ▸ hmem)
    obtain ⟨p, hp⟩ := hspecial
    have hc : Z.fromSpecStalk (j y) (PrimeSpectrum.comap (j.stalkMap y).hom p) =
        j (Y.fromSpecStalk y p) :=
      congrArg (fun f : Spec (Y.presheaf.stalk y) ⟶ Z => f p)
        (Scheme.SpecMap_stalkMap_fromSpecStalk (f := j) (x := y))
    have hq : PrimeSpectrum.comap (j.stalkMap y).hom p = q :=
      (Z.fromSpecStalk (j y)).isEmbedding.injective (hc.trans (congrArg j hp |>.trans hw))
    rw [← hq]
    exact Ideal.ker_le_comap _

omit [IsClosedImmersion j] in
theorem regular (f : Z ⟶ Line) [Flat (j ≫ f)] (c : ℂ) :
    letI := (j.stalkMap y).hom.toAlgebra
    IsSMulRegular (Y.presheaf.stalk y) (Affine.ParameterFiber.germ ℂ f (j y) c) := by
  intro x x' h
  change (j.stalkMap y) (Affine.ParameterFiber.germ ℂ f (j y) c) * x =
    (j.stalkMap y) (Affine.ParameterFiber.germ ℂ f (j y) c) * x' at h
  rw [← Affine.ParameterRestriction.comp] at h
  exact Flat.AffineParameter.regular ℂ (j ≫ f) y c h

theorem parameter_mem_iff {T : Scheme} {f : Z ⟶ Line} {i : T ⟶ Z}
    {b : T ⟶ Spec (.of ℂ)} {c : ℂ} (h : IsPullback i b f (evalPoint c)) (x : T)
    (q : PrimeSpectrum (Z.presheaf.stalk (i x))) :
    Affine.ParameterFiber.germ ℂ f (i x) c ∈ q.asIdeal ↔
      Z.fromSpecStalk (i x) q ∈ Set.range i := by
  let : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  let : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  let : Algebra (Z.presheaf.stalk (i x)) (T.presheaf.stalk x) := (i.stalkMap x).hom.toAlgebra
  have hh := mem_support_iff i x q
  rw [Module.support_of_algebra] at hh
  change RingHom.ker (i.stalkMap x).hom ≤ q.asIdeal ↔ _ at hh
  rw [fibre_stalk_kernel h x, Ideal.span_le, Set.singleton_subset_iff] at hh
  exact hh

theorem eq_componentGenericPoint_of_specializes {T : Scheme} (C : irreducibleComponents T)
    {z : T} (hz : z ⤳ componentGenericPoint T C) :
      z = componentGenericPoint T C := by
  let : PartialOrder T := specializationOrder T
  have hmax : IsMax (componentGenericPoint T C) := by
    apply (irreducibleSetEquivPoints.isMax_apply).mpr
    intro W hW
    exact C.property.2 W.isIrreducible hW
  exact le_antisymm (hmax hz) hz

variable {T : Scheme} {f : Z ⟶ Line} {i : T ⟶ Z}
  {b : T ⟶ Spec (.of ℂ)} {c : ℂ} (h : IsPullback i b f (evalPoint c))

theorem closed_range_fibre_intersection [IsClosedImmersion i] {x : (pullback i j : Scheme)}
    {z : Z} (hz : z ∈ Set.range j) (hi : z ∈ Set.range i)
    (hs : z ⤳ j (pullback.snd i j x)) :
    ∃ v : (pullback i j : Scheme), v ⤳ x ∧ j (pullback.snd i j v) = z := by
  obtain ⟨w, hw⟩ := hz
  have hw' : w ∈ Set.range (pullback.snd i j) := by
    rw [Scheme.Pullback.range_snd]
    change j w ∈ Set.range i
    exact hw.symm ▸ hi
  obtain ⟨v, hv⟩ := hw'
  have he : j (pullback.snd i j v) = z := (congrArg j hv).trans hw
  let k := pullback.snd i j ≫ j
  let : IsClosedImmersion k := inferInstanceAs (IsClosedImmersion (pullback.snd i j ≫ j))
  refine ⟨v, k.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp ?_, he⟩
  change j (pullback.snd i j v) ⤳ j (pullback.snd i j x)
  rwa [he]

include h in
theorem isolated_at_fibre_component (C : irreducibleComponents (pullback i j : Scheme)) :
    let x := componentGenericPoint (pullback i j) C
    let y := pullback.snd i j x
    let R := Z.presheaf.stalk (j y)
    let : Algebra R (Y.presheaf.stalk y) := (j.stalkMap y).hom.toAlgebra
    let r := Affine.ParameterFiber.germ ℂ f (j y) c
    Module.support R (Y.presheaf.stalk y) ∩ Module.support R (R ⧸ Ideal.span {r}) ⊆
      {IsLocalRing.closedPoint R} := by
  dsimp only
  let x := componentGenericPoint (pullback i j) C
  let y := pullback.snd i j x
  let R := Z.presheaf.stalk (j y)
  let r := Affine.ParameterFiber.germ ℂ f (j y) c
  let : Algebra R (Y.presheaf.stalk y) := (j.stalkMap y).hom.toAlgebra
  let : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  let : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  have he : i (pullback.fst i j x) = j y :=
    congrArg (fun k : pullback i j ⟶ Z => k x) pullback.condition
  intro q hq
  change q ∈ Module.support R (Y.presheaf.stalk y) ∩ Module.support R (R ⧸ Ideal.span {r}) at hq
  have hqj := (mem_support_iff j y q).mp hq.1
  have hqr := hq.2
  rw [Module.support_of_algebra, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] at hqr
  have hqi : Z.fromSpecStalk (j y) q ∈ Set.range i := by
    have ha (w : Z) (hw : i (pullback.fst i j x) = w)
        (p : PrimeSpectrum (Z.presheaf.stalk w)) :
        Affine.ParameterFiber.germ ℂ f w c ∈ p.asIdeal →
        Z.fromSpecStalk w p ∈ Set.range i := by
      subst w
      exact (parameter_mem_iff h _ p).mp
    exact ha (j y) he q (hqr (Ideal.subset_span (Set.mem_singleton r)))
  have hqz : Z.fromSpecStalk (j y) q ⤳ j y := by
    have hmem : Z.fromSpecStalk (j y) q ∈ Set.range (Z.fromSpecStalk (j y)) := ⟨q, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at hmem
  obtain ⟨v, hv, hvq⟩ := closed_range_fibre_intersection j hqj hqi hqz
  have hve : v = x := eq_componentGenericPoint_of_specializes C hv
  apply Set.mem_singleton_iff.mpr
  apply (Z.fromSpecStalk (j y)).isEmbedding.injective
  rw [Scheme.fromSpecStalk_closedPoint, ← hvq, hve]

include h in
theorem quotient_length_at_fibre_point (x : (pullback i j : Scheme)) :
    let y := pullback.snd i j x
    let R := Z.presheaf.stalk (j y)
    let A := Y.presheaf.stalk y
    let : Algebra R A := (j.stalkMap y).hom.toAlgebra
    let r := Affine.ParameterFiber.germ ℂ f (j y) c
    Module.length R (QuotSMulTop r A) =
      Module.length ((pullback i j : Scheme).presheaf.stalk x) ((pullback i j : Scheme).presheaf.stalk x) := by
  dsimp only
  let y := pullback.snd i j x
  let R := Z.presheaf.stalk (j y)
  let A := Y.presheaf.stalk y
  let B := (pullback i j : Scheme).presheaf.stalk x
  let : Algebra R A := (j.stalkMap y).hom.toAlgebra
  let r := Affine.ParameterFiber.germ ℂ f (j y) c
  have hbase : IsPullback (pullback.snd i j) (pullback.fst i j ≫ b) (j ≫ f) (evalPoint c) :=
    (IsPullback.of_hasPullback i j).flip.paste_vert h
  let E := A ⧸ Ideal.span {Affine.ParameterFiber.germ ℂ (j ≫ f) y c}
  let e : E ≃+* B := fibre_stalk_equiv hbase x
  let : Algebra E B := e.toRingHom.toAlgebra
  let e' : E ≃ₐ[E] B := { e with commutes' := fun _ => rfl }
  change Module.length R (QuotSMulTop r A) = Module.length B B
  rw [Principal.Order.quotient_length R A (j.stalkMap_surjective y) r]
  change Ring.ord A ((j.stalkMap y) r) = Module.length B B
  rw [← Affine.ParameterRestriction.comp j f y c]
  change Module.length A E = Module.length B B
  exact (Module.length_eq_of_surjective (M := E)
    (show Function.Surjective (algebraMap A E) from Ideal.Quotient.mk_surjective)).trans
      (e'.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective (M := B) e.surjective))

omit [IsClosedImmersion j] in
include h in
theorem germ_in_maximalIdeal (x : (pullback i j : Scheme)) :
    Affine.ParameterFiber.germ ℂ f (j (pullback.snd i j x)) c ∈
      maximalIdeal (Z.presheaf.stalk (j (pullback.snd i j x))) := by
  apply (Affine.ParameterFiber.germ_mem_maximalIdeal ℂ f (j (pullback.snd i j x)) c).mpr
  have he : j (pullback.snd i j x) = i (pullback.fst i j x) :=
    (congrArg (fun k : pullback i j ⟶ Z => k x) pullback.condition).symm
  have hpoint := congrArg (fun k : T ⟶ Line => k (pullback.fst i j x)) h.w
  change f (i (pullback.fst i j x)) = evalPoint c (b (pullback.fst i j x)) at hpoint
  rw [he, hpoint, ← Affine.ParameterFiber.point_spec]
  congr
  exact Subsingleton.elim _ _

include h in
theorem exists_weighted_order_at_fibre_component
    [IsIntegral Z] [IsLocallyNoetherian Z] [Flat f] [Flat (j ≫ f)]
    (C : irreducibleComponents (pullback i j : Scheme)) :
    let x := componentGenericPoint (pullback i j) C
    let y := pullback.snd i j x
    let R := Z.presheaf.stalk (j y)
    let A := Y.presheaf.stalk y
    let B := (pullback i j : Scheme).presheaf.stalk x
    let : Algebra R A := (j.stalkMap y).hom.toAlgebra
    let r := Affine.ParameterFiber.germ ℂ f (j y) c
    ∃ S : Finset (PrimeSpectrum R),
      (∀ p, p ∈ S ↔ Z.fromSpecStalk (j y) p ∈ Set.range j ∧ p ≠ closedPoint R) ∧
      ((Module.length B B).toNat : ℚ) =
        ∑ p ∈ S, ((FiltrationBaseLength.length R (Localization.AtPrime p.asIdeal)
          (ModuleCat.of R A)).toNat : ℚ) *
          ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal r)).toNat : ℚ) := by
  dsimp only
  let x := componentGenericPoint (pullback i j) C
  let y := pullback.snd i j x
  let R := Z.presheaf.stalk (j y)
  let A := Y.presheaf.stalk y
  let : Algebra R A := (j.stalkMap y).hom.toAlgebra
  let : Module.Finite R A := RingHom.Finite.of_surjective _ (j.stalkMap_surjective y)
  let r := Affine.ParameterFiber.germ ℂ f (j y) c
  have hr := Flat.AffineParameter.nonzero ℂ f (j y) c
  have hrm : r ∈ maximalIdeal R := germ_in_maximalIdeal j h x
  obtain ⟨S, hS, hlen⟩ := MumfordUpstream.PrincipalFibreMultiplicity.exists_weightedOrderSum_of_isolated_fibre
    R r hr hrm (ModuleCat.of R A) (regular j y f c) (isolated_at_fibre_component j h C)
  refine ⟨S, fun p => (hS p).trans (and_congr_left' (mem_support_iff j y p)), ?_⟩
  rw [← quotient_length_at_fibre_point j h x]
  exact hlen

include h in
theorem exists_total_component_at_nonclosed_prime
    [IsLocallyNoetherian Z]
    (C : irreducibleComponents (pullback i j : Scheme))
    (p : PrimeSpectrum (Z.presheaf.stalk (j (pullback.snd i j (componentGenericPoint (pullback i j) C)))))
    (hp : Z.fromSpecStalk (j (pullback.snd i j (componentGenericPoint (pullback i j) C))) p ∈
      Set.range j)
    (hpne : p ≠ closedPoint (Z.presheaf.stalk (j (pullback.snd i j
      (componentGenericPoint (pullback i j) C))))) :
    ∃ D : irreducibleComponents Y,
      j (componentGenericPoint Y D) =
        Z.fromSpecStalk (j (pullback.snd i j (componentGenericPoint (pullback i j) C))) p := by
  let x := componentGenericPoint (pullback i j) C
  let y := pullback.snd i j x
  let R := Z.presheaf.stalk (j y)
  let A := Y.presheaf.stalk y
  let : Algebra R A := (j.stalkMap y).hom.toAlgebra
  let : Module.Finite R A := RingHom.Finite.of_surjective _ (j.stalkMap_surjective y)
  let r := Affine.ParameterFiber.germ ℂ f (j y) c
  have hrm : r ∈ maximalIdeal R := germ_in_maximalIdeal j h x
  obtain ⟨w, hw⟩ := hp
  let D : irreducibleComponents Y := ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  have hη : componentGenericPoint Y D ⤳ w := by
    rw [specializes_iff_mem_closure, show closure {componentGenericPoint Y D} = D.val from
      D.property.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ D.property)]
    exact mem_irreducibleComponent
  have hηZ := hη.map j.continuous
  rw [hw] at hηZ
  have hy : Z.fromSpecStalk (j y) p ⤳ j y := by
    have hm : Z.fromSpecStalk (j y) p ∈ Set.range (Z.fromSpecStalk (j y)) := ⟨p, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at hm
  have hm : j (componentGenericPoint Y D) ∈ Set.range (Z.fromSpecStalk (j y)) := by
    rw [Scheme.range_fromSpecStalk]
    exact hηZ.trans hy
  obtain ⟨q, hq⟩ := hm
  have hqp : q.asIdeal ≤ p.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr
    ((Z.fromSpecStalk (j y)).isEmbedding.isInducing.specializes_iff.mp (hq.symm ▸ hηZ))
  have hqS : q ∈ Module.support R A := (mem_support_iff j y q).mpr ⟨_, hq.symm⟩
  have hpS : p ∈ Module.support R A := Module.mem_support_mono hqp hqS
  have he := IsolatedParameterDimension.minimal R (ModuleCat.of R A) r
    (isolated_at_fibre_component j h C) hrm p hpS hpne q hqS hqp
  exact ⟨D, hq.symm.trans (congrArg (Z.fromSpecStalk (j y)) he)⟩

#print axioms fibre_stalk_equiv
#print axioms mem_support_iff
#print axioms regular
#print axioms parameter_mem_iff
#print axioms eq_componentGenericPoint_of_specializes
#print axioms isolated_at_fibre_component
#print axioms quotient_length_at_fibre_point
#print axioms exists_weighted_order_at_fibre_component
#print axioms exists_total_component_at_nonclosed_prime

end
end MumfordUpstream.PolynomialFlatFibreStalk
