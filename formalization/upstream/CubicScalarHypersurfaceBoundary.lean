import MumfordUpstream.GaussianLineBoundaryCoordinates
import MumfordUpstream.BoundaryMonomialDenseChart
import MumfordUpstream.RelativeToricBoundaryBaseChange
import MumfordUpstream.CubicRelativeBoundarySaturation
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! The complement of the exceptional-coordinate divisor is dense at
every point admitting the actual transverse hypersurface chart. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev m (g : P) := Ideal.Quotient.mk (Ideal.span {g})
private abbrev sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

/-- Density at the pointed hypersurface chart follows from the literal
étale polynomial coordinates over the scalar field. -/
theorem scalarHypersurfaceBoundary_point_mem_closure
    (g : P) (k : Fin 29) (y : Fin 5 → ℂ) (χ : hypersurfaceRing g →+* ℂ)
    (hχ : χ.comp (m g) = (eval y).comp (MvPolynomial.map (RingHom.id ℂ)))
    (h : RelativeEtaleBoundaryCoordinates (RingHom.id ℂ) y g) :
    sp χ (IsLocalRing.closedPoint ℂ) ∈ closure
      (hypersurfaceInAmbient g ⁻¹ᵁ PrimeSpectrum.basicOpen
        (relativeExceptionalBoundaryEquation (A := ℂ) k) : Set (Spec (.of (hypersurfaceRing g)))) := by
  classical
  obtain ⟨n,B,_,j,v,z,hj,hv,hz,_,axis,_,hAxis⟩ :=
    exists_relativeEtaleBoundaryChart g y (RingHom.id ℂ) χ hχ h
  have hzX (i : Fin 5) : z (j (m g (X i))) = y i := by
    have h₁ := RingHom.congr_fun hz (m g (X i))
    have h₂ := RingHom.congr_fun hχ (X i : P)
    exact h₁.trans (by simpa [MvPolynomial.map_X,MvPolynomial.eval_X] using h₂)
  let x (i : Fin 5) := j (m g (X i))
  let d (i : Fin 5) := if i ∈ chartExceptionalAxes k then 1 else 0
  let read (i : {i // z (x i) = 0}) : ↥(vanishingCoordinates y) :=
    ⟨i.val,by simpa [vanishingCoordinates] using (hzX i).symm.trans i.property⟩
  let axis' (i : {i // z (x i) = 0}) := axis (read i)
  have hx (i : {i // z (x i) = 0}) : v (X (axis' i)) = x i :=
    hAxis (read i)
  have hEt : Etale (sp v) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hv
  let : Etale (sp v) := hEt
  have hvOpen : IsOpenMap (PrimeSpectrum.comap v) := (sp v).isOpenMap
  have hC := mem_closure_boundaryMonomial_of_open_chart v z x d axis' hx hvOpen
  let a := relativeExceptionalBoundaryEquation (A := ℂ) k
  have hProd : ∏ i, x i ^ d i = j (m g a) := by
    calc
      _ = ∏ i : Fin 5, if i ∈ chartExceptionalAxes k then x i else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ chartExceptionalAxes k <;> simp [d,hi]
      _ = ∏ i ∈ chartExceptionalAxes k, x i := by
        rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
        congr 1
        ext i
        simp
      _ = _ := by simp only [a,relativeExceptionalBoundaryEquation,map_prod,x]
  rw [hProd] at hC
  let U := PrimeSpectrum.basicOpen (m g a)
  have hU : (sp j) ⁻¹' (U : Set (PrimeSpectrum (hypersurfaceRing g))) =
      (PrimeSpectrum.basicOpen (j (m g a)) : Set (PrimeSpectrum B)) := rfl
  have hClosed : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  have hpt : (sp z) (IsLocalRing.closedPoint ℂ) = PrimeSpectrum.comap z ⟨⊥,Ideal.isPrime_bot⟩ := by
    apply PrimeSpectrum.ext
    exact congrArg (Ideal.comap z) hClosed
  have hClosure : (sp z) (IsLocalRing.closedPoint ℂ) ∈ closure ((sp j) ⁻¹' (U : Set (PrimeSpectrum (hypersurfaceRing g)))) := by
    rwa [hU,hpt]
  have hTarget : sp j ((sp z) (IsLocalRing.closedPoint ℂ)) ∈ closure (U : Set (PrimeSpectrum (hypersurfaceRing g))) :=
    closure_mono (image_preimage_subset _ _) (image_closure_subset_closure_image (sp j).continuous ⟨_,hClosure,rfl⟩)
  have he : sp z ≫ sp j = sp χ := by
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hz]
  change (sp z ≫ sp j) (IsLocalRing.closedPoint ℂ) ∈ closure _ at hTarget
  rw [he] at hTarget
  exact hTarget

#print axioms scalarHypersurfaceBoundary_point_mem_closure

end
end MumfordUpstream.CubicAmbientTopology
