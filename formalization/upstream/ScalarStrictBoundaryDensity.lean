import MumfordUpstream.CubicScalarHypersurfaceBoundary
import MumfordUpstream.AffineHypersurfaceBaseChange
import MumfordUpstream.PointedEtaleSpanBaseChange

/-! Pulling the pointed common chart to the scalar fibre preserves
density of the actual marked regular open at the given point. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Set
open Mumford.Cubic Mumford.Cubic.Toric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

private abbrev m {A : Type} [CommRing A] (g : MvPolynomial (Fin 5) A) :=
  Ideal.Quotient.mk (Ideal.span {g})
private abbrev sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
private abbrev O {A : Type} [CommRing A] (g : MvPolynomial (Fin 5) A) (k : Fin 29) :=
  hypersurfaceInAmbient g ⁻¹ᵁ PrimeSpectrum.basicOpen (relativeExceptionalBoundaryEquation (A := A) k)

private theorem scalarCubicPoint_factor {R : Type} [CommRing R] (η : R →+* ℂ)
    (g : MvPolynomial (Fin 5) R) (c : Fin 5 → ℂ) (χ : hypersurfaceRing g →+* ℂ)
    (hχ : χ.comp (m g) = (eval c).comp (MvPolynomial.map η)) :
    ∃ χ₀ : hypersurfaceRing (g.map η) →+* ℂ,
      χ₀.comp (m (g.map η)) = (eval c).comp (MvPolynomial.map (RingHom.id ℂ)) ∧
      χ₀.comp (hypersurfaceCoefficientMap η g) = χ ∧
      sp χ₀ ≫ relativeHypersurfaceStructure (g.map η) = 𝟙 _ := by
  have hg0 : eval c (g.map η) = 0 := by
    have h := (RingHom.congr_fun hχ g).symm
    change eval c (g.map η) = χ (m g g) at h
    rw [show m g g = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),map_zero] at h
    exact h
  let χ₀ := Ideal.Quotient.lift (Ideal.span {g.map η}) (eval c) (by
    intro z hz
    have hK : Ideal.span {g.map η} ≤ RingHom.ker (eval c) := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact RingHom.mem_ker.mpr hg0
    exact RingHom.mem_ker.mp (hK hz))
  have h₀ : χ₀.comp (m (g.map η)) = eval c := rfl
  refine ⟨χ₀,?_,?_,?_⟩
  · refine h₀.trans (RingHom.ext fun w => ?_)
    change eval c w = eval c (MvPolynomial.map (RingHom.id ℂ) w)
    rw [MvPolynomial.map_id]
  · apply RingHom.ext
    intro z
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
    change χ₀ (hypersurfaceCoefficientMap η g (m g w)) = χ (m g w)
    rw [hypersurfaceCoefficientMap_mk]
    exact (RingHom.congr_fun hχ w).symm
  · change sp χ₀ ≫ sp (algebraMap ℂ (hypersurfaceRing (g.map η))) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    have hh : χ₀.comp (algebraMap ℂ (hypersurfaceRing (g.map η))) = RingHom.id ℂ := by
      apply RingHom.ext
      intro z
      change (χ₀.comp (m (g.map η))) (C z) = z
      rw [h₀,eval_C]
    rw [hh,CommRingCat.ofHom_id,Spec.map_id]

private theorem scalarBoundary_pullback {R : Type} [CommRing R] (η : R →+* ℂ)
    (g : MvPolynomial (Fin 5) R) (k : Fin 29) :
    (sp (hypersurfaceCoefficientMap η g)) ⁻¹ᵁ O g k = O (g.map η) k := by
  change PrimeSpectrum.basicOpen (hypersurfaceCoefficientMap η g
    (m g (relativeExceptionalBoundaryEquation (A := R) k))) = _
  rw [hypersurfaceCoefficientMap_mk]
  have h : MvPolynomial.map η (relativeExceptionalBoundaryEquation (A := R) k) =
      relativeExceptionalBoundaryEquation (A := ℂ) k := by
    simp only [relativeExceptionalBoundaryEquation,map_prod,map_X]
  rw [h]
  rfl

/-- The scalar point over a marked centre lies in the closure of the
regular open, as seen on the same pointed algebraic chart. -/
theorem scalarBoundary_point_mem_closure_of_etale {R : Type} [CommRing R]
    {X Y : Scheme.{0}} (f : X ⟶ Spec (.of R)) (η : R →+* ℂ)
    (x : Spec (.of ℂ) ⟶ pullback f (sp η)) (hx : x ≫ pullback.snd f (sp η) = 𝟙 _)
    (U : X.Opens) (g : MvPolynomial (Fin 5) R) (k : Fin 29)
    (u : Y ⟶ X) (v : Y ⟶ Spec (.of (hypersurfaceRing g))) [Etale u] [Etale v]
    (y : Spec (.of ℂ) ⟶ Y) (χ : hypersurfaceRing g →+* ℂ) (c : Fin 5 → ℂ)
    (hy : y ≫ u = x ≫ pullback.fst f (sp η)) (hy' : y ≫ v = sp χ)
    (hBase : u ≫ f = v ≫ relativeHypersurfaceStructure g)
    (hOpen : u ⁻¹ᵁ U = v ⁻¹ᵁ O g k)
    (hχ : χ.comp (m g) = (eval c).comp (MvPolynomial.map η))
    (h : RelativeEtaleBoundaryCoordinates η c g) :
    x (IsLocalRing.closedPoint ℂ) ∈ closure
      (pullback.fst f (sp η) ⁻¹ᵁ U : Set ↥(pullback f (sp η))) := by
  let g₀ := g.map η
  let a₀ := sp (hypersurfaceCoefficientMap η g)
  let b₀ := relativeHypersurfaceStructure g₀
  let H := hypersurfaceCoefficientMap_isPullback η g
  obtain ⟨χ₀,hχ₀,hχ₁,hχ₂⟩ := scalarCubicPoint_factor η g c χ hχ
  obtain ⟨T,a,b,t,ha,hb,hta,htb,hT,hU⟩ :=
    exists_pointedEtaleSpan_baseChange f (relativeHypersurfaceStructure g) (sp η)
      u v hBase a₀ b₀ H x y hy U (O g k) hOpen
  let : Etale a := ha
  let : Etale b := hb
  have hX : t ≫ b = sp χ₀ := by
    apply H.hom_ext
    · rw [htb,hy',← Spec.map_comp,← CommRingCat.ofHom_comp,hχ₁]
    · rw [Category.assoc,← hT,← Category.assoc,hta,hx,hχ₂]
  have hCert : RelativeEtaleBoundaryCoordinates (RingHom.id ℂ) c g₀ :=
    relativeEtaleBoundaryCoordinates_map η (RingHom.id ℂ) c g h
  let cp : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
  have hV : b (t cp) ∈ closure (O g₀ k : Set (Spec (.of (hypersurfaceRing g₀)))) := by
    change (t ≫ b) cp ∈ closure _
    rw [hX]
    exact scalarHypersurfaceBoundary_point_mem_closure g₀ k c χ₀ hχ₀ hCert
  have hL : t cp ∈ closure (b ⁻¹' (O g₀ k : Set (Spec (.of (hypersurfaceRing g₀))))) := by
    rw [← b.isOpenMap.preimage_closure_eq_closure_preimage b.continuous]
    exact hV
  rw [scalarBoundary_pullback η g k] at hU
  let V := pullback.fst f (sp η) ⁻¹ᵁ U
  have hU' : (a ⁻¹' (V : Set ↥(pullback f (sp η)))) =
      b ⁻¹' (O g₀ k : Set (Spec (.of (hypersurfaceRing g₀)))) := congrArg SetLike.coe hU
  rw [← hU'] at hL
  have hZ : a (t cp) ∈ closure (V : Set ↥(pullback f (sp η))) :=
    closure_mono (image_preimage_subset _ _) (image_closure_subset_closure_image a.continuous ⟨_,hL,rfl⟩)
  change (t ≫ a) cp ∈ closure _ at hZ
  rwa [hta] at hZ

#print axioms scalarBoundary_point_mem_closure_of_etale

end
end MumfordUpstream.CubicAmbientTopology
