import Mumford.PolynomialParameterSpecialization
import MumfordUpstream.AffineSchemeImageFlatBaseChange
import Mathlib.RingTheory.Polynomial.Ideal
import OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.KernelAffineImage

/-! The scheme-theoretic fibre of an affine polynomial parameter
has the pulled-back principal ideal. -/

namespace MumfordUpstream.PolynomialFibrePrincipalOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open Mumford.PolynomialParameter

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k]

abbrev evalPoint (c : k) : Spec (.of k) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))

def equation (c : k) : Γ(Spec (.of k[X]), ⊤) :=
  (Scheme.ΓSpecIso (.of k[X])).inv (Polynomial.X - Polynomial.C c)

theorem evalPoint_isClosedImmersion (c : k) : IsClosedImmersion (evalPoint c) :=
  IsClosedImmersion.spec_of_surjective _ (fun t => ⟨Polynomial.C t, Polynomial.eval_C⟩)

theorem fibre_range {X T : Scheme.{0}} {f : X ⟶ Spec (.of k[X])} {i : T ⟶ X}
    {b : T ⟶ Spec (.of k)} {c : k} (h : IsPullback i b f (evalPoint c)) :
    Set.range i = (X.basicOpen (f.appTop (equation c)) : Set X)ᶜ := by
  have h₀ : Set.range (evalPoint c) =
      ((Spec (.of k[X])).basicOpen (equation c)).1ᶜ := by
    rw [equation, basicOpen_eq_of_affine]
    change Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom c)) = _
    have hSurj : Function.Surjective (Polynomial.evalRingHom c) :=
      fun t => ⟨Polynomial.C t, Polynomial.eval_C⟩
    rw [range_comap_of_surjective _ _ hSurj,
      Polynomial.ker_evalRingHom, PrimeSpectrum.zeroLocus_span]
    ext x
    simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.mem_compl_iff]
    change Polynomial.X - Polynomial.C c ∈ x.asIdeal ↔ ¬¬ (Polynomial.X - Polynomial.C c ∈ x.asIdeal)
    exact not_not.symm
  have hsur : Function.Surjective h.isoPullback.inv :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso h.isoPullback.symm)).surjective
  have hi : Set.range i = Set.range (pullback.fst f (evalPoint c)) := by
    calc
      Set.range i = Set.range (i ∘ h.isoPullback.inv) := (hsur.range_comp i).symm
      _ = Set.range (pullback.fst f (evalPoint c)) := congrArg
        (fun j : pullback f (evalPoint c) ⟶ X => Set.range j) h.isoPullback_inv_fst
  rw [hi, Scheme.Pullback.range_fst, h₀]
  change (f ⁻¹ᵁ (Spec (.of k[X])).basicOpen (equation c)).1ᶜ = _
  exact congrArg (fun U : X.Opens => (U : Set X)ᶜ) (Scheme.preimage_basicOpen_top f (equation c))

/-- In an affine chart, the actual fibre restriction on regular functions
has exactly the generated parameter ideal as its kernel. -/
theorem affine_fibre_kernel {R : Type} [CommRing R]
    (m : k[X] →+* R) (c : k) :
    let f := Spec.map (CommRingCat.ofHom m)
    RingHom.ker (pullback.fst f (evalPoint c)).appTop.hom =
      Ideal.span (Set.singleton (f.appTop (equation c))) := by
  intro f
  let : Algebra k R := (m.comp Polynomial.C).toAlgebra
  let u := m Polynomial.X
  have hu : (Polynomial.aeval (R := k) u).toRingHom = m := by
    apply Polynomial.ringHom_ext
    · intro a
      exact Polynomial.aeval_C u a
    · exact Polynomial.aeval_X u
  let q : Spec (.of (FibreRing u c)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (specialization u c).toRingHom)
  have hp : IsPullback q (Spec.map (CommRingCat.ofHom (algebraMap k (FibreRing u c)))) f (evalPoint c) := by
    change IsPullback q _ (Spec.map (CommRingCat.ofHom m)) (evalPoint c)
    rw [← hu]
    exact specialization_isPullback u c
  have he := hp.isoPullback_inv_fst
  have hk : (pullback.fst f (evalPoint c)).ker = q.ker := by
    rw [← he, Scheme.Hom.ker_comp_of_isIso]
  have htop := congrArg (fun I : (Spec (.of R)).IdealSheafData =>
    I.ideal ⟨⊤, isAffineOpen_top _⟩) hk
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply] at htop
  change RingHom.ker (pullback.fst f (evalPoint c)).appTop.hom = RingHom.ker q.appTop.hom at htop
  rw [htop, specMapKerTop]
  change (RingHom.ker (Ideal.Quotient.mk (equationIdeal u c))).comap _ = _
  rw [Ideal.mk_ker, equationIdeal]
  let G := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  change (Ideal.span {u - algebraMap k R c}).comap G.toRingHom = _
  have hmap : (Ideal.span {u - algebraMap k R c}).comap G.toRingHom =
      (Ideal.span {u - algebraMap k R c}).map G.symm.toRingHom :=
    (Ideal.map_comap_of_equiv G.symm).symm
  rw [hmap, Ideal.map_span, Set.image_singleton]
  congr 2
  apply G.injective
  change G (G.symm (u - algebraMap k R c)) = (Scheme.ΓSpecIso (.of R)).hom (f.appTop (equation c))
  rw [G.apply_symm_apply]
  have hNat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom m)
  have hNat' := ConcreteCategory.congr_hom hNat (equation c)
  change (Scheme.ΓSpecIso (.of R)).hom (f.appTop (equation c)) =
    m ((Scheme.ΓSpecIso (.of k[X])).hom (equation c)) at hNat'
  rw [hNat']
  simp only [equation, Iso.inv_hom_id_apply, map_sub]
  rfl

/-- The equation is principal with the same generator on every affine
chart of the total scheme, including charts containing the fibre. -/
theorem fibre_kernel_on_affine {X T : Scheme.{0}} {f : X ⟶ Spec (.of k[X])}
    {i : T ⟶ X} {b : T ⟶ Spec (.of k)} {c : k} (h : IsPullback i b f (evalPoint c))
    (U : X.affineOpens) :
    RingHom.ker (i.app U.1).hom =
      Ideal.span (Set.singleton (X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op
        (f.appTop (equation c)))) := by
  let : IsClosedImmersion (evalPoint c) := evalPoint_isClosedImmersion c
  let : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  let A := Spec Γ(X, U.1)
  let j : A ⟶ X := U.2.fromSpec
  let V := pullback i j
  let p : V ⟶ A := pullback.snd i j
  let q : V ⟶ T := pullback.fst i j
  have h₀ : IsPullback p q j i := (IsPullback.of_hasPullback i j).flip
  have h₁ : IsPullback p (q ≫ b) (j ≫ f) (evalPoint c) := h₀.paste_vert h
  obtain ⟨m, hm⟩ := Spec.map_surjective (j ≫ f)
  have h₂ : IsPullback p (q ≫ b) (Spec.map m) (evalPoint c) := hm.symm ▸ h₁
  have hk : (pullback.fst (Spec.map m) (evalPoint c)).ker = p.ker := by
    rw [← h₂.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso]
  have hkTop := congrArg (fun I : A.IdealSheafData => I.ideal ⟨⊤, isAffineOpen_top A⟩) hk
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply] at hkTop
  change RingHom.ker (pullback.fst (Spec.map m) (evalPoint c)).appTop.hom =
    RingHom.ker p.appTop.hom at hkTop
  have hSection : (Spec.map m).appTop (equation c) = j.appTop (f.appTop (equation c)) := by
    rw [hm, Scheme.Hom.comp_appTop]
    rfl
  have hk₀ : RingHom.ker p.appTop.hom =
      Ideal.span (Set.singleton (j.appTop (f.appTop (equation c)))) := by
    rw [← hkTop, ← hSection]
    exact affine_fibre_kernel m.hom c
  have hk₁ := OAI.AlgebraicGeometry.Divisors.LineBundles.Principal.KernelAffineImage.BundleCycles.principalKernel_on_affineImage
    i j q p h₀ (f.appTop (equation c)) hk₀
  have hImage : j ''ᵁ (⊤ : A.Opens) = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact U.2.opensRange_fromSpec
  rw [hImage] at hk₁
  exact hk₁

#print axioms fibre_range
#print axioms affine_fibre_kernel
#print axioms fibre_kernel_on_affine

end

end MumfordUpstream.PolynomialFibrePrincipalOpen

