import Mumford.CubicToricTransverse
import MumfordUpstream.ComplexHypersurfaceSmoothPoint

/-! The closed intersection of any selected Newton coordinate divisors
with the strict hypersurface has its literal specialized polynomial equation.
A retained partial is nonzero at every point over the singular origin. -/

namespace MumfordUpstream.CubicNewtonCoordinateCuts

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

abbrev Chart := MvPolynomial (Fin 5) ℂ
abbrev Retained (S : Finset (Fin 5)) := {j : Fin 5 // j ∉ S}
abbrev FacePolynomial (S : Finset (Fin 5)) := MvPolynomial (Retained S) ℂ

def coordinateCut (S : Finset (Fin 5)) : Chart →+* FacePolynomial S :=
  eval₂Hom C (fun j => if h : j ∉ S then X ⟨j,h⟩ else 0)

@[simp] theorem coordinateCut_X (S : Finset (Fin 5)) (j : Fin 5) :
    coordinateCut S (X j) = if h : j ∉ S then X ⟨j,h⟩ else 0 := by
  simp [coordinateCut]

@[simp] theorem coordinateCut_C (S : Finset (Fin 5)) (c : ℂ) :
    coordinateCut S (C c) = C c := by simp [coordinateCut]

theorem coordinateCut_eval (S : Finset (Fin 5)) (y : Fin 5 → ℂ)
    (hS : ∀ j ∈ S, y j = 0) (P : Chart) :
    eval (fun j : Retained S => y j.val) (coordinateCut S P) = eval y P := by
  have h : (eval (fun j : Retained S => y j.val)).comp (coordinateCut S) = eval y := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      by_cases hj : j ∈ S
      · simp [hj,hS j hj]
      · simp [hj]
  exact RingHom.congr_fun h P

theorem coordinateCut_pderiv (S : Finset (Fin 5)) (i : Retained S) (P : Chart) :
    pderiv i (coordinateCut S P) = coordinateCut S (pderiv i.val P) := by
  have hX (j : Fin 5) : pderiv i (coordinateCut S (X j)) = coordinateCut S (pderiv i.val (X j)) := by
    by_cases hij : i.val = j
    · subst j
      simp [i.property]
    · rw [pderiv_X_of_ne (Ne.symm hij), map_zero, coordinateCut_X]
      split
      · exact pderiv_X_of_ne (fun h => hij (congrArg Subtype.val h.symm))
      · exact (pderiv i).map_zero
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f j hf => simp only [map_mul,pderiv_mul,map_add,hf,hX]

def cutIdeal (S : Finset (Fin 5)) (P : Chart) : Ideal Chart :=
  Ideal.span ({P} ∪ X '' (S : Set (Fin 5)))

abbrev cutRing (S : Finset (Fin 5)) (P : Chart) := Chart ⧸ cutIdeal S P

/-- The multiple coordinate cut is the exact closed subscheme given by
the specialized principal equation in the affine space of retained variables. -/
def cutQuotientEquiv (S : Finset (Fin 5)) (P : Chart) :
    cutRing S P ≃ₐ[ℂ] hypersurfaceRing (coordinateCut S P) := by
  let I := cutIdeal S P
  let J := Ideal.span {coordinateCut S P}
  let qA : Chart →+* Chart ⧸ I := Ideal.Quotient.mk _
  let qB : FacePolynomial S →+* FacePolynomial S ⧸ J := Ideal.Quotient.mk _
  let δ := coordinateCut S
  let ρ : FacePolynomial S →+* Chart := (rename (R := ℂ) Subtype.val).toRingHom
  have hx (j : Fin 5) (h : j ∈ S) : qA (X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨j,h,rfl⟩))
  have hp : qA P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl))
  have hρδ : δ.comp ρ = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [δ,ρ]
    · intro j
      simp [δ,ρ,j.property]
  have hδρ : (qA.comp ρ).comp δ = qA := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [δ,ρ]
    · intro j
      by_cases h : j ∈ S
      · simp [δ,ρ,h,hx j h]
      · simp [δ,ρ,h]
  have hI : I ≤ J.comap δ := by
    apply Ideal.span_le.mpr
    rintro _ (h | ⟨j,hj,rfl⟩)
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact Ideal.subset_span rfl
    · change δ (X j) ∈ J
      have hj' : j ∈ S := hj
      simp [δ,hj']
  have hJ : J ≤ RingHom.ker (qA.comp ρ) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    change ((qA.comp ρ).comp δ) P = 0
    rw [hδρ]
    exact hp
  let AtoB := Ideal.quotientMap J δ hI
  let BtoA := Ideal.Quotient.lift J (qA.comp ρ) hJ
  have hAB : AtoB.comp BtoA = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro f
    change qB (δ (ρ f)) = qB f
    exact congrArg qB (RingHom.congr_fun hρδ f)
  have hBA : BtoA.comp AtoB = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro f
    change ((qA.comp ρ).comp δ) f = qA f
    exact RingHom.congr_fun hδρ f
  refine { RingEquiv.ofRingHom AtoB BtoA hAB hBA with commutes' := ?_ }
  intro c
  change qB (δ (C c)) = qB (C c)
  rw [coordinateCut_C]

@[simp] theorem cutQuotientEquiv_mk (S : Finset (Fin 5)) (P g : Chart) :
    cutQuotientEquiv S P (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (coordinateCut S g) := rfl

/-- The retained transverse coordinate is a genuine smoothness witness on
every coordinate cut of every certified Newton chart over the origin. -/
theorem coordinateCut_transverse_over_origin
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (k : Fin 29) (S : Finset (Fin 5)) (y : Fin 5 → ℂ) (hS : ∀ j ∈ S, y j = 0)
    (hO : monomialMap k y = 0)
    (hP : eval y (strictPolynomial k (normalizedLocalPolynomial κ δ f + G)) = 0) :
    let P := coordinateCut S (strictPolynomial k (normalizedLocalPolynomial κ δ f + G))
    let z : Retained S → ℂ := fun j => y j.val
    eval z P = 0 ∧ ∃ j : Retained S, eval z (pderiv j P) ≠ 0 := by
  refine ⟨(coordinateCut_eval S y hS _).trans hP,?_⟩
  obtain ⟨i,hi,hd⟩ := strictPolynomial_transverse_over_origin κ δ f hκ ht G hG k y hO hP
  let j : Retained S := ⟨i,fun hs => hi (hS i hs)⟩
  refine ⟨j,?_⟩
  rw [coordinateCut_pderiv, coordinateCut_eval S y hS]
  exact hd

abbrev cutStructure (S : Finset (Fin 5)) (P : Chart) : Spec (.of (cutRing S P)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (cutRing S P)))

instance cutStructure_finitePresentation (S : Finset (Fin 5)) (P : Chart) :
    LocallyOfFinitePresentation (cutStructure S P) := by
  rw [cutStructure, LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.finitePresentation_algebraMap.mpr
    ((Algebra.FinitePresentation.of_finiteType (R := ℂ) (A := cutRing S P)).mp inferInstance)

private theorem smoothLocus_congr {A B : Scheme.{0}} {f g : A ⟶ B}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

/-- Smoothness of the scheme-theoretic multiple coordinate cut at a
complex point whose Newton projection is the original singular origin. -/
theorem cut_mem_smoothLocus_over_origin
    (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
    (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ p ∈ G.support, p .z = 0 ∧ 5 ≤ ∑ i, p i)
    (k : Fin 29) (S : Finset (Fin 5)) :
    let p := strictPolynomial k (normalizedLocalPolynomial κ δ f + G)
    ∀ χ : cutRing S p →ₐ[ℂ] ℂ,
      monomialMap k (fun i => χ (Ideal.Quotient.mk (cutIdeal S p) (X i))) = 0 →
      Spec.map (CommRingCat.ofHom χ.toRingHom) (IsLocalRing.closedPoint ℂ) ∈
        (cutStructure S p).smoothLocus := by
  let p := strictPolynomial k (normalizedLocalPolynomial κ δ f + G)
  dsimp only
  intro χ hO
  let q := Ideal.Quotient.mk (cutIdeal S p)
  let y : Fin 5 → ℂ := fun i => χ (q (X i))
  have hy (i : Fin 5) (hi : i ∈ S) : y i = 0 := by
    change χ (q (X i)) = 0
    rw [show q (X i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i,hi,rfl⟩)),
      map_zero]
  have hev : χ.toRingHom.comp q = eval y := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (χ.commutes c).trans (eval_C (f := y) c).symm
    · intro i
      exact (eval_X (f := y) i).symm
  have hp : eval y p = 0 := by
    rw [← RingHom.congr_fun hev p]
    change χ (q p) = 0
    rw [show q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl)), map_zero]
  let P := coordinateCut S p
  let q' := Ideal.Quotient.mk (Ideal.span {P})
  let e := cutQuotientEquiv S p
  let χ' := χ.comp e.symm.toAlgHom
  let z : Retained S → ℂ := fun i => y i.val
  have he : χ'.toRingHom.comp q' = eval z := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (χ'.commutes c).trans (eval_C (f := z) c).symm
    · intro i
      have hi : e (q (X i.val)) = q' (X i) := by
        rw [cutQuotientEquiv_mk, coordinateCut_X, dite_eq_left i.property]
      change χ (e.symm (q' (X i))) = eval z (X i)
      rw [← hi,e.symm_apply_apply,eval_X]
  obtain ⟨_,i,hi⟩ := coordinateCut_transverse_over_origin κ δ f hκ ht G hG k S y hy hO hp
  let Y := Spec (.of (hypersurfaceRing P))
  let v : Y ⟶ Spec (.of (cutRing S p)) := Spec.map (CommRingCat.ofHom e.toRingHom)
  let u : Spec (.of ℂ) ⟶ Y := Spec.map (CommRingCat.ofHom χ'.toRingHom)
  have hAt : u (IsLocalRing.closedPoint ℂ) ∈ (complexHypersurfaceStructure P).smoothLocus := by
    apply mem_hypersurfaceSmoothLocus_of_partial P i
    change χ' (q' (pderiv i P)) ∉ IsLocalRing.maximalIdeal ℂ
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact (RingHom.congr_fun he _).trans_ne hi
  have hv : v ≫ cutStructure S p = complexHypersurfaceStructure P := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (cutRing S p))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply congrArg CommRingCat.ofHom
    apply RingHom.ext
    intro c
    exact e.commutes c
  have hu : u ≫ v = Spec.map (CommRingCat.ofHom χ.toRingHom) := by
    change Spec.map (CommRingCat.ofHom χ'.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply congrArg CommRingCat.ofHom
    apply RingHom.ext
    intro c
    change χ (e.symm (e c)) = χ c
    rw [e.symm_apply_apply]
  let : IsIso (CommRingCat.ofHom e.toRingHom) := Iso.isIso_hom e.toRingEquiv.toCommRingCatIso
  let : IsIso v := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  have hAt' : u (IsLocalRing.closedPoint ℂ) ∈ (v ≫ cutStructure S p).smoothLocus := by
    rw [smoothLocus_congr hv]
    exact hAt
  rw [← Scheme.Hom.preimage_smoothLocus_eq v (cutStructure S p)] at hAt'
  change (u ≫ v) (IsLocalRing.closedPoint ℂ) ∈ (cutStructure S p).smoothLocus at hAt'
  rwa [hu] at hAt'

#print axioms cutQuotientEquiv
#print axioms coordinateCut_transverse_over_origin
#print axioms cut_mem_smoothLocus_over_origin

end
end MumfordUpstream.CubicNewtonCoordinateCuts
