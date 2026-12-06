import MumfordUpstream.RelativeHypersurfaceSmoothPoint
import Mathlib.AlgebraicGeometry.Limits

/-! Coefficient base change for a principal affine hypersurface. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A B ι : Type} [CommRing A] [CommRing B]

private abbrev q {R : Type} [CommRing R] (g : MvPolynomial ι R) :
    MvPolynomial ι R →+* hypersurfaceRing g := Ideal.Quotient.mk (Ideal.span {g})

/-- The ring map of the base change applies the coefficient map and retains all variables. -/
def hypersurfaceCoefficientMap (f : A →+* B) (g : MvPolynomial ι A) :
    hypersurfaceRing g →+* hypersurfaceRing (g.map f) :=
  Ideal.Quotient.lift _ ((q (g.map f)).comp (MvPolynomial.map f)) (by
    change Ideal.span {g} ≤ RingHom.ker ((q (g.map f)).comp (MvPolynomial.map f))
    rw [Ideal.span_singleton_le_iff_mem]
    apply RingHom.mem_ker.mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

@[simp] theorem hypersurfaceCoefficientMap_mk (f : A →+* B) (g p : MvPolynomial ι A) :
    hypersurfaceCoefficientMap f g (q g p) = q (g.map f) (p.map f) := rfl

private abbrev F (g : MvPolynomial ι A) := CommRingCat.ofHom (algebraMap A (hypersurfaceRing g))
private abbrev G (f : A →+* B) := CommRingCat.ofHom f
private abbrev J (f : A →+* B) (g : MvPolynomial ι A) := CommRingCat.ofHom (hypersurfaceCoefficientMap f g)

private theorem pushoutSquare (f : A →+* B) (g : MvPolynomial ι A) : F g ≫ J f g = G f ≫ F (g.map f) := by
  apply CommRingCat.hom_ext
  ext a
  change hypersurfaceCoefficientMap f g (q g (C a)) = q (g.map f) (C (f a))
  rw [hypersurfaceCoefficientMap_mk,MvPolynomial.map_C]

private abbrev rawLeft {f : A →+* B} {g : MvPolynomial ι A} (s : PushoutCocone (F g) (G f)) :=
  s.inl.hom.comp (q g)

private def polynomialDesc {f : A →+* B} {g : MvPolynomial ι A} (s : PushoutCocone (F g) (G f)) :
    MvPolynomial ι B →+* s.pt := MvPolynomial.eval₂Hom s.inr.hom (fun i => rawLeft s (X i))

private theorem polynomialDesc_comp {f : A →+* B} {g : MvPolynomial ι A} (s : PushoutCocone (F g) (G f)) :
    (polynomialDesc s).comp (MvPolynomial.map f) = rawLeft s := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,MvPolynomial.map_C,polynomialDesc,MvPolynomial.eval₂Hom_C]
    exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) a).symm
  · intro i
    simp [polynomialDesc]

private def ringDesc {f : A →+* B} {g : MvPolynomial ι A} (s : PushoutCocone (F g) (G f)) :
    CommRingCat.of (hypersurfaceRing (g.map f)) ⟶ s.pt :=
  CommRingCat.ofHom (Ideal.Quotient.lift _ (polynomialDesc s) (by
    change Ideal.span {g.map f} ≤ RingHom.ker (polynomialDesc s)
    rw [Ideal.span_singleton_le_iff_mem]
    apply RingHom.mem_ker.mpr
    have h := RingHom.congr_fun (polynomialDesc_comp s) g
    change polynomialDesc s (g.map f) = s.inl.hom (q g g) at h
    rw [show q g g = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),map_zero] at h
    exact h))

private theorem ringDesc_left {f : A →+* B} {g : MvPolynomial ι A} (s : PushoutCocone (F g) (G f)) :
    J f g ≫ ringDesc s = s.inl := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact RingHom.congr_fun (polynomialDesc_comp s) p

private theorem ringDesc_right {f : A →+* B} {g : MvPolynomial ι A} (s : PushoutCocone (F g) (G f)) :
    F (g.map f) ≫ ringDesc s = s.inr := by
  apply CommRingCat.hom_ext
  ext b
  change polynomialDesc s (C b) = s.inr.hom b
  exact MvPolynomial.eval₂Hom_C _ _ _

/-- Coefficient change is a pushout on the ring of a principal hypersurface. -/
theorem hypersurfaceCoefficientMap_isPushout (f : A →+* B) (g : MvPolynomial ι A) :
    IsPushout (F g) (G f) (J f g) (F (g.map f)) := by
  refine ⟨⟨pushoutSquare f g⟩,⟨PushoutCocone.IsColimit.mk _ ringDesc ringDesc_left ringDesc_right ?_⟩⟩
  intro s m hL hR
  apply CommRingCat.hom_ext
  have h : m.hom.comp (q (g.map f)) = polynomialDesc s := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change m.hom (q (g.map f) (C b)) = polynomialDesc s (C b)
      rw [polynomialDesc,MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hR) b
    · intro i
      have hh := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hL) (q g (X i))
      change m.hom (hypersurfaceCoefficientMap f g (q g (X i))) = rawLeft s (X i) at hh
      simp only [hypersurfaceCoefficientMap_mk,MvPolynomial.map_X] at hh
      change m.hom (q (g.map f) (X i)) = polynomialDesc s (X i)
      simpa only [polynomialDesc,MvPolynomial.eval₂Hom_X'] using hh
  apply RingHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact RingHom.congr_fun h p

/-- The base change square is Cartesian on schemes. -/
theorem hypersurfaceCoefficientMap_isPullback (f : A →+* B) (g : MvPolynomial ι A) :
    IsPullback (Spec.map (J f g)) (relativeHypersurfaceStructure (g.map f))
      (relativeHypersurfaceStructure g) (Spec.map (G f)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (hypersurfaceCoefficientMap_isPushout f g)

/-- A distinguished principal open of a hypersurface follows the same
polynomial under coefficient change. -/
theorem hypersurfaceCoefficientMap_preimage_basicOpen (f : A →+* B) (g p : MvPolynomial ι A) :
    (Spec.map (J f g)) ⁻¹ᵁ PrimeSpectrum.basicOpen (q g p) = PrimeSpectrum.basicOpen (q (g.map f) (p.map f)) := by
  rw [SpecMap_preimage_basicOpen]
  rfl

/-- At a point above the specified coefficient character, the coordinates
of the base-changed hypersurface have the same values as before. -/
theorem hypersurfaceCoefficientMap_character (f : A →+* B) (g : MvPolynomial ι A)
    {K : Type} [CommRing K] (η : B →+* K) (c : ι → K)
    (χ : hypersurfaceRing g →+* K) (χ' : hypersurfaceRing (g.map f) →+* K)
    (hχ : χ.comp (q g) = (eval c).comp (MvPolynomial.map (η.comp f)))
    (hχ' : χ'.comp (hypersurfaceCoefficientMap f g) = χ)
    (hη : χ'.comp (algebraMap B (hypersurfaceRing (g.map f))) = η) :
    χ'.comp (q (g.map f)) = (eval c).comp (MvPolynomial.map η) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    have hb : χ' (q (g.map f) (C b)) = η b := RingHom.congr_fun hη b
    simpa only [RingHom.comp_apply,MvPolynomial.map_C,eval_C] using hb
  · intro i
    have h := RingHom.congr_fun hχ' (q g (X i))
    have h' := RingHom.congr_fun hχ (X i)
    simp only [RingHom.comp_apply,hypersurfaceCoefficientMap_mk,MvPolynomial.map_X,eval_X] at h h' ⊢
    exact h.trans h'

#print axioms hypersurfaceCoefficientMap_isPullback
#print axioms hypersurfaceCoefficientMap_character

end
end MumfordUpstream
