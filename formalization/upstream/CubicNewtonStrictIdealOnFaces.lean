import MumfordUpstream.CubicNewtonStrictIdeal
import MumfordUpstream.CubicNewtonCartierIdealOnFaces
import MumfordUpstream.CartierLogDifferentialBasis

/-! The principal strict equation and its transition units in the
actual structure sheaf on the Newton affine faces. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Resolution.Blowups
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev X := witnessNewtonScheme
private abbrev R (S : NewtonFace) := Γ(X,openFace S)
private abbrev U (S : NewtonFace) : X.affineOpens :=
  ⟨openFace S,isAffineOpen_opensRange (witnessNewtonFaceOpen S)⟩

def newtonStrictSection (F : MvPolynomial NewtonVariable ℂ) (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) : R S :=
  (faceSectionRingIso S).inv (faceStrictEquation a F S ha)

def newtonStrictSectionUnit (S : NewtonFace) (a b : Fin 29) (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    (R S)ˣ := Units.map (faceSectionRingIso S).inv.hom.toMonoidHom (faceHeightTransition S a b ha hb rayMinimum)

theorem newtonStrictSection_restrict (F : MvPolynomial NewtonVariable ℂ) {S T : NewtonFace}
    (h : S ≤ T) (a : Fin 29) (ha : T ≤ maximalFace a) :
    X.presheaf.map (homOfLE (openFace_le h)).op (newtonStrictSection F T a ha) =
      newtonStrictSection F S a (h.trans ha) := by
  let e := (faceSectionRingIso S).commRingCatIsoToRingEquiv
  let d := (faceSectionRingIso T).commRingCatIsoToRingEquiv
  apply e.injective
  have he := ConcreteCategory.congr_hom (faceSectionRingIso_restrict h) (newtonStrictSection F T a ha)
  change e (X.presheaf.map (homOfLE (openFace_le h)).op (d.symm (faceStrictEquation a F T ha))) =
    rayRingRestriction h (d (d.symm (faceStrictEquation a F T ha))) at he
  change e (X.presheaf.map (homOfLE (openFace_le h)).op (d.symm (faceStrictEquation a F T ha))) =
    e (e.symm (faceStrictEquation a F S (h.trans ha)))
  rw [he,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  change (rayRingRestriction h).comp (rayRingRestriction ha) _ = rayRingRestriction (h.trans ha) _
  rw [rayRingRestriction_comp]

variable (κ δ : ℂ) (f : NewtonAxis → Polynomial ℂ) (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f)
  (G : MvPolynomial NewtonVariable ℂ) (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)

private abbrev F := normalizedLocalPolynomial κ δ f + G
private abbrev I := newtonStrictIdeal (F κ δ f G)

include hκ ht hG in
theorem newtonStrictSection_transition (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) :
    newtonStrictSection (F κ δ f G) S b hb =
      (newtonStrictSectionUnit S a b ha hb).val * newtonStrictSection (F κ δ f G) S a ha := by
  let e := (faceSectionRingIso S).commRingCatIsoToRingEquiv
  change e.symm (faceStrictEquation b (F κ δ f G) S hb) =
    e.symm (faceHeightTransition S a b ha hb rayMinimum).val * e.symm (faceStrictEquation a (F κ δ f G) S ha)
  rw [← map_mul,faceStrictEquation_overlap κ δ f hκ ht G hG S a b ha hb]

include hκ ht hG in
theorem newtonStrictIdeal_maximalFace_comap (a : Fin 29) :
    (I κ δ f G).comap (witnessNewtonFaceOpen (maximalFace a)) =
      (affineDivisorSchemeInclusion (NewtonFaceRing (maximalFace a))
        (faceStrictEquation a (F κ δ f G) (maximalFace a) le_rfl)).ker := by
  let P := MvPolynomial (Fin 5) ℂ
  let A := NewtonFaceRing (maximalFace a)
  let e := actualNewtonChartPolynomialEquiv a
  let E := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let g := witnessNewtonFaceOpen (maximalFace a)
  have he : E.inv ≫ witnessNewtonPolynomialChart a = g := by
    change E.inv ≫ E.hom ≫ g = g
    rw [Iso.inv_hom_id_assoc]
  change (I κ δ f G).comap g = _
  rw [← he,Scheme.IdealSheafData.comap_comp,newtonStrictIdeal_comap_chart κ δ f hκ ht G hG a]
  let : Algebra P A := e.symm.toRingHom.toAlgebra
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {strictPolynomial a (F κ δ f G)})))).ker.comap
    (Spec.map (CommRingCat.ofHom (algebraMap P A))) = _
  rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap,Ideal.map_span,Set.image_singleton]
  have hEq : (algebraMap P A) (strictPolynomial a (F κ δ f G)) =
      faceStrictEquation a (F κ δ f G) (maximalFace a) le_rfl := by
    change e.symm (strictPolynomial a (F κ δ f G)) =
      rayRingRestriction (S := maximalFace a) le_rfl (e.symm (strictPolynomial a (F κ δ f G)))
    simp [rayRingRestriction_refl]
  rw [hEq]
  rfl

include hκ ht hG in
theorem newtonStrictIdeal_maximalFace_principal (a : Fin 29) :
    (I κ δ f G).ideal (U (maximalFace a)) = Ideal.span {newtonStrictSection (F κ δ f G) (maximalFace a) a le_rfl} := by
  let S := maximalFace a
  let A := NewtonFaceRing S
  let g := witnessNewtonFaceOpen S
  let p := faceStrictEquation a (F κ δ f G) S le_rfl
  let B : (Spec (CommRingCat.of A)).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let V : X.affineOpens := ⟨g ''ᵁ B.1,B.2.image_of_isOpenImmersion g⟩
  let e := g.appIso B.1
  let t := affineTopEquation A p
  have h : ((I κ δ f G).comap g).ideal B = Ideal.span {t} := by
    change ((I κ δ f G).comap (witnessNewtonFaceOpen (maximalFace a))).ideal B = _
    rw [newtonStrictIdeal_maximalFace_comap κ δ f hκ ht G hG a,Scheme.Hom.ker_apply]
    exact affineTopConormalIdeal_principal A p
  have hV : (I κ δ f G).ideal V = Ideal.span {e.inv t} := by
    have hcomap : ((I κ δ f G).ideal V).comap e.inv.hom = Ideal.span {t} :=
      ((I κ δ f G).ideal_comap_of_isOpenImmersion g B).symm.trans h
    have he := congrArg (Ideal.map e.inv.hom) hcomap
    rwa [Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso e.inv).surjective,
      Ideal.map_span, Set.image_singleton] at he
  have hVW : V.1 = (U S).1 := g.image_top_eq_opensRange
  change (I κ δ f G).ideal (U S) = _
  rw [← (I κ δ f G).map_ideal (U := U S) (V := V) hVW.ge,hV,Ideal.map_span,Set.image_singleton]
  congr 1

include hκ ht hG in
theorem newtonStrictIdeal_face_principal (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    (I κ δ f G).ideal (U S) = Ideal.span {newtonStrictSection (F κ δ f G) S a ha} := by
  rw [← (I κ δ f G).map_ideal (U := U S) (V := U (maximalFace a)) (openFace_le ha),
    newtonStrictIdeal_maximalFace_principal κ δ f hκ ht G hG a,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun x => Ideal.span {x}) (newtonStrictSection_restrict (F κ δ f G) ha a le_rfl)

include hκ ht hG in
theorem newtonStrictSection_isRegular (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    IsRegular (newtonStrictSection (F κ δ f G) S a ha) := by
  let b := actualNewtonChartPolynomialEquiv a
  let e := (faceSectionRingIso (maximalFace a)).commRingCatIsoToRingEquiv
  let g := strictPolynomial a (F κ δ f G)
  have hg := normalizedStrictEquation_isRegular κ δ f hκ ht G hG a
  have hb := RegularRingEquiv.BundleCycles.regular_ringEquiv b.symm g hg
  have hMax : IsRegular (newtonStrictSection (F κ δ f G) (maximalFace a) a le_rfl) := by
    have h := RegularRingEquiv.BundleCycles.regular_ringEquiv e.symm (b.symm g) hb
    change IsRegular (e.symm (rayRingRestriction (S := maximalFace a) le_rfl (b.symm g)))
    simpa only [rayRingRestriction_refl,RingHom.id_apply] using h
  let Z : Over complexBase := Over.mk (witnessNewtonToAmbient ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)))
  have h := (regularPrincipal_restrict_affine Z (I κ δ f G) (V := U (maximalFace a)) (U := U S)
    (openFace_le ha) (newtonStrictSection (F κ δ f G) (maximalFace a) a le_rfl) hMax
    (newtonStrictIdeal_maximalFace_principal κ δ f hκ ht G hG a)).1
  change IsRegular (X.presheaf.map (homOfLE (openFace_le ha)).op
    (newtonStrictSection (F κ δ f G) (maximalFace a) a le_rfl)) at h
  rwa [newtonStrictSection_restrict (F κ δ f G) ha a le_rfl] at h

#print axioms newtonStrictIdeal_face_principal
#print axioms newtonStrictSection_transition
#print axioms newtonStrictSection_isRegular

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
