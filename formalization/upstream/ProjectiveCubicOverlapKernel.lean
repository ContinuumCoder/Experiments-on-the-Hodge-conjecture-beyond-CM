import MumfordUpstream.CubicAlgebraicDivisorOverlap

/-! Homogeneous cubic equations defining the same principal ideal after a diagonal projective transition glue as closed subschemes. -/

namespace MumfordUpstream.CubicAlgebraicDivisorOverlap

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal HomogeneousLocalization MvPolynomial Opposite
open CubicAlgebraicDivisorCharts CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {A B : Type} [CommRing A] [CommRing B]

private abbrev G := gradedCoordinates B

private def constantFraction {s : MvPolynomial (Fin 5) B} (hs : s ∈ G (B := B) 1) (a : B) : Away G s :=
  Away.mk G hs 0 (C a) (isHomogeneous_C (Fin 5) a)

private theorem constantFraction_val {s : MvPolynomial (Fin 5) B} (hs : s ∈ G (B := B) 1) (a : B) :
    (constantFraction hs a).val = Localization.mk (C a) 1 := by
  change Localization.mk (C a) (⟨s ^ 0, 0, rfl⟩ : Submonoid.powers s) = Localization.mk (C a) 1
  exact congrArg (Localization.mk (C a)) (Subtype.ext (pow_zero s))

private theorem constantFraction_mul {s : MvPolynomial (Fin 5) B} (hs : s ∈ G (B := B) 1) (a b : B) :
    constantFraction hs a * constantFraction hs b = constantFraction hs (a * b) := by
  apply HomogeneousLocalization.val_injective
  rw [val_mul,constantFraction_val,constantFraction_val,constantFraction_val,Localization.mk_mul,← map_mul,mul_one]

private theorem constantFraction_one {s : MvPolynomial (Fin 5) B} (hs : s ∈ G (B := B) 1) :
    constantFraction hs (1 : B) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [constantFraction_val,val_one,map_one,Localization.mk_one]

private theorem constantFraction_isUnit {s : MvPolynomial (Fin 5) B} (hs : s ∈ G (B := B) 1) (u : Bˣ) :
    IsUnit (constantFraction hs (u : B)) :=
  ⟨⟨constantFraction hs (u : B),constantFraction hs (↑u⁻¹ : B),
    (constantFraction_mul hs _ _).trans ((congrArg (constantFraction hs) u.mul_inv).trans (constantFraction_one hs)),
    (constantFraction_mul hs _ _).trans ((congrArg (constantFraction hs) u.inv_mul).trans (constantFraction_one hs))⟩,rfl⟩

private theorem chartEquation_pullback (f : gradedCoordinates A →+*ᵍ gradedCoordinates B)
    (hf : (gradedCoordinates B)₊ ≤ (gradedCoordinates A)₊.map f)
    (F : gradedCoordinates A 3) (i : Fin 5) (v : MvPolynomial (Fin 5) B)
    (hv : f (X i) = v) (hvHom : v ∈ gradedCoordinates B 1)
    (hV : Proj.basicOpen (gradedCoordinates B) v ≤ (Proj.map f hf) ⁻¹ᵁ (cubicCoordinateOpen A i).1) :
    ((Proj.map f hf).appLE (cubicCoordinateOpen A i).1 (Proj.basicOpen (gradedCoordinates B) v) hV).hom
        (cubicChartEquation F i) =
      (Proj.awayToSection (gradedCoordinates B) v).hom
        (Away.mk (gradedCoordinates B) hvHom 3 (f F) (f.map_mem F.property)) := by
  subst v
  have ha := Proj.awayToSection_comp_appLE f hf (SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one A i)
  have h := congrArg (fun f => f.hom (cubicChartFraction F i)) ha
  have hh : Away.map f (X i) (cubicChartFraction F i) =
      Away.mk (gradedCoordinates B) hvHom 3 (f F) (f.map_mem F.property) := Away.map_mk _ _ _ _ _ _
  exact h.trans (congrArg (Proj.awayToSection (gradedCoordinates B) (f (X i))).hom hh)

/-- Uniform diagonal coordinate scalings and a unit relating the homogeneous
forms force equality of the two pullback ideal sheaves. -/
theorem cubicOverlap_equalKernel
    (f g : gradedCoordinates A →+*ᵍ gradedCoordinates B)
    (hf : (gradedCoordinates B)₊ ≤ (gradedCoordinates A)₊.map f)
    (hg : (gradedCoordinates B)₊ ≤ (gradedCoordinates A)₊.map g)
    [IsOpenImmersion (Proj.map f hf)] [IsOpenImmersion (Proj.map g hg)]
    (F F' : gradedCoordinates A 3) (d : Fin 5 → Bˣ) (u : Bˣ)
    (hfX : ∀ i : Fin 5, f (X i) = C (d i : B) * X i)
    (hgX : ∀ i : Fin 5, g (X i) = X i)
    (hForm : C (u : B) * f F = g F') :
    (pullback.snd (cubicChartImmersion F) (Proj.map f hf)).ker =
      (pullback.snd (cubicChartImmersion F') (Proj.map g hg)).ker := by
  have hCoordinate (i : Fin 5) : Proj.basicOpen (gradedCoordinates B) (f (X i)) = (cubicCoordinateOpen B i).1 := by
    have hTop : Proj.basicOpen (gradedCoordinates B) (C (d i : B)) = ⊤ := by
      apply top_unique
      intro q _
      change C (d i : B) ∉ q.asHomogeneousIdeal.toIdeal
      intro hq
      exact q.isPrime.ne_top (q.asHomogeneousIdeal.toIdeal.eq_top_of_isUnit_mem hq ((d i).isUnit.map C))
    rw [hfX i,Proj.basicOpen_mul,hTop,top_inf_eq]
  let scaled (i : Fin 5) : (Proj (gradedCoordinates B)).affineOpens :=
    ⟨Proj.basicOpen (gradedCoordinates B) (f (X i)),(hCoordinate i).symm ▸ (cubicCoordinateOpen B i).2⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top scaled
  · change (⨆ i, Proj.basicOpen (gradedCoordinates B) (f (X i))) = ⊤
    simp only [hCoordinate]
    exact MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := B)
  intro i
  let Xᵢ := (X i : MvPolynomial (Fin 5) B)
  let x := (X i : MvPolynomial (Fin 5) A)
  let c : MvPolynomial (Fin 5) B := C (d i : B)
  let hx := SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one A i
  let hXᵢ := SpaceChart.MvPolynomial.X_mem_homogeneousSubmodule_one B i
  let hFx := f.map_mem hx
  let hc : c ∈ gradedCoordinates B 0 := isHomogeneous_C (Fin 5) (d i : B)
  let U := cubicCoordinateOpen A i
  let V := scaled i
  let W := cubicCoordinateOpen B i
  have hVW : V.1 ≤ W.1 := le_of_eq (hCoordinate i)
  have hF : V.1 ≤ (Proj.map f hf) ⁻¹ᵁ U.1 := by
    rw [Proj.map_preimage_basicOpen]
  have hG₀ : W.1 ≤ (Proj.map g hg) ⁻¹ᵁ U.1 := by
    rw [Proj.map_preimage_basicOpen,hgX i]
  have hG : V.1 ≤ (Proj.map g hg) ⁻¹ᵁ U.1 := hVW.trans hG₀
  let a := (Proj.map f hf).appLE U.1 V.1 hF
  let b := (Proj.map g hg).appLE U.1 V.1 hG
  have ea := kernelIdeal_openPullback (cubicChartImmersion F)
    (pullback.snd (cubicChartImmersion F) (Proj.map f hf))
    (pullback.fst (cubicChartImmersion F) (Proj.map f hf)) (Proj.map f hf)
    (IsPullback.of_hasPullback _ _).flip U V hF
  have eb := kernelIdeal_openPullback (cubicChartImmersion F')
    (pullback.snd (cubicChartImmersion F') (Proj.map g hg))
    (pullback.fst (cubicChartImmersion F') (Proj.map g hg)) (Proj.map g hg)
    (IsPullback.of_hasPullback _ _).flip U V hG
  rw [ea,eb,cubicChartImmersion_kernel,cubicChartImmersion_kernel,Ideal.map_span,Ideal.map_span,
    Set.image_singleton,Set.image_singleton]
  suffices h : ∃ v : Γ(Proj (gradedCoordinates B), V.1), IsUnit v ∧
      b.hom (cubicChartEquation F' i) = v * a.hom (cubicChartEquation F i) by
    obtain ⟨v,hv,he⟩ := h
    rw [he,Ideal.span_singleton_mul_left_unit hv]
  -- Work first in the two homogeneous localizations, where all fractions are explicit.
  let p : Away (gradedCoordinates B) (f x) := Away.mk (gradedCoordinates B) hFx 3 (f F) (f.map_mem F.property)
  let q : Away (gradedCoordinates B) Xᵢ := Away.mk (gradedCoordinates B) hXᵢ 3 (g F') (g.map_mem F'.property)
  let t := awayMap (gradedCoordinates B) hc ((hfX i).trans (mul_comm c Xᵢ))
  let v := constantFraction hFx (u * d i ^ 3 : Bˣ).val
  have hq : t q = v * p := by
    apply HomogeneousLocalization.val_injective
    simp only [t,p,q,v,constantFraction,awayMap_mk,HomogeneousLocalization.val_mul,Away.val_mk,
      Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,pow_zero]
    rw [Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
    refine ⟨1,?_⟩
    simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul]
    rw [← hForm]
    ring
  let E := Proj.awayToSection (gradedCoordinates B) (f x)
  have ha : a.hom (cubicChartEquation F i) = E.hom p :=
    chartEquation_pullback f hf F i (f x) rfl hFx hF
  have hb : b.hom (cubicChartEquation F' i) = E.hom (t q) := by
    have hn := Proj.awayMap_awayToSection (gradedCoordinates B) hc ((hfX i).trans (mul_comm c Xᵢ))
    have hq' := congrArg (fun k => k.hom q) hn
    change ((Proj.map g hg).appLE U.1 V.1 hG).hom (cubicChartEquation F' i) = _
    rw [← Scheme.Hom.appLE_map _ hG₀ (homOfLE hVW).op,CommRingCat.comp_apply,
      chartEquation_pullback g hg F' i Xᵢ (hgX i) hXᵢ hG₀]
    exact hq'.symm
  refine ⟨E.hom v,(constantFraction_isUnit hFx _).map E.hom,?_⟩
  rw [ha,hb,hq,map_mul]

#print axioms cubicOverlap_equalKernel

end
end MumfordUpstream.CubicAlgebraicDivisorOverlap
