import MumfordUpstream.GaussianParameterUnitBoundary

/-! The marked affine product inside the actual five compact curve schemes. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Mumford.Cubic MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 160000
set_option synthInstance.maxSize 4000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

private def affineTensorSchemeIso (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] :
    affineSchemeOver ℂ (A ⊗[ℂ] B) ≅ (affineSchemeOver ℂ A ⨯ affineSchemeOver ℂ B) := by
  let U := affineSchemeOver ℂ A
  let V := affineSchemeOver ℂ B
  let e := (AlgebraicGeometry.pullbackSpecIso ℂ A B).symm ≪≫ (Over.prodLeftIsoPullback U V).symm
  refine Over.isoMk e ?_
  rw [← (prod.fst (X := U) (Y := V)).w]
  let ψ : Spec (.of (A ⊗[ℂ] B)) ⟶ pullback U.hom V.hom := (AlgebraicGeometry.pullbackSpecIso ℂ A B).inv
  have hF : (Over.prodLeftIsoPullback U V).inv ≫ (prod.fst (X := U) (Y := V)).left =
      pullback.fst U.hom V.hom := Over.prodLeftIsoPullback_inv_fst U V
  change (ψ ≫ (Over.prodLeftIsoPullback U V).inv) ≫ (prod.fst (X := U) (Y := V)).left ≫ U.hom = _
  rw [← Category.assoc, Category.assoc ψ, hF]
  change (AlgebraicGeometry.pullbackSpecIso ℂ A B).inv ≫
    pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) = _
  rw [← AlgebraicGeometry.pullbackSpecIso_hom_base, Iso.inv_hom_id_assoc]
  rfl

@[reassoc] private theorem affineTensorSchemeIso_fst (A B : Type)
    [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] :
    (affineTensorSchemeIso A B).hom ≫ prod.fst =
      affineAlgHomOverSpecEquiv ℂ A (A ⊗[ℂ] B) Algebra.TensorProduct.includeLeft := by
  apply Over.OverMorphism.ext
  let ψ : Spec (.of (A ⊗[ℂ] B)) ⟶ pullback (affineSchemeOver ℂ A).hom (affineSchemeOver ℂ B).hom :=
    (AlgebraicGeometry.pullbackSpecIso ℂ A B).inv
  change ((ψ ≫
    (Over.prodLeftIsoPullback (affineSchemeOver ℂ A) (affineSchemeOver ℂ B)).inv) ≫
      (prod.fst (X := affineSchemeOver ℂ A) (Y := affineSchemeOver ℂ B)).left) = _
  rw [Category.assoc,Over.prodLeftIsoPullback_inv_fst]
  exact AlgebraicGeometry.pullbackSpecIso_inv_fst ℂ A B

@[reassoc] private theorem affineTensorSchemeIso_snd (A B : Type)
    [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] :
    (affineTensorSchemeIso A B).hom ≫ prod.snd =
      affineAlgHomOverSpecEquiv ℂ B (A ⊗[ℂ] B) Algebra.TensorProduct.includeRight := by
  apply Over.OverMorphism.ext
  let ψ : Spec (.of (A ⊗[ℂ] B)) ⟶ pullback (affineSchemeOver ℂ A).hom (affineSchemeOver ℂ B).hom :=
    (AlgebraicGeometry.pullbackSpecIso ℂ A B).inv
  change ((ψ ≫
    (Over.prodLeftIsoPullback (affineSchemeOver ℂ A) (affineSchemeOver ℂ B)).inv) ≫
      (prod.snd (X := affineSchemeOver ℂ A) (Y := affineSchemeOver ℂ B)).left) = _
  rw [Category.assoc,Over.prodLeftIsoPullback_inv_snd]
  exact AlgebraicGeometry.pullbackSpecIso_inv_snd ℂ A B

@[reassoc] private theorem affineSpecComposition {A B C : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
    (u : A →ₐ[ℂ] B) (w : B →ₐ[ℂ] C) :
    affineAlgHomOverSpecEquiv ℂ B C w ≫ affineAlgHomOverSpecEquiv ℂ A B u =
      affineAlgHomOverSpecEquiv ℂ A C (w.comp u) := by
  apply Over.OverMorphism.ext
  exact (Spec.map_comp (CommRingCat.ofHom u.toRingHom) (CommRingCat.ofHom w.toRingHom)).symm

theorem overProdMap_isOpenImmersion {U V X Y : CS} (i : U ⟶ X) (j : V ⟶ Y)
    [IsOpenImmersion i.left] [IsOpenImmersion j.left] : IsOpenImmersion (prod.map i j).left := by
  let e := Over.prodLeftIsoPullback U V
  let f := Over.prodLeftIsoPullback X Y
  let h := pullback.map U.hom V.hom X.hom Y.hom i.left j.left (𝟙 _)
    ((Category.comp_id _).trans i.w.symm) ((Category.comp_id _).trans j.w.symm)
  have hmap : (prod.map i j).left = e.hom ≫ h ≫ f.inv := by
    apply (cancel_mono f.hom).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, f, e, h, Over.prodLeftIsoPullback_hom_fst,
        Over.prodLeftIsoPullback_inv_fst, pullback.map, pullback.lift_fst,
        Over.prodLeftIsoPullback_hom_fst_assoc, ← Over.comp_left, prod.map_fst]
    · simp only [Category.assoc, f, e, h, Over.prodLeftIsoPullback_hom_snd,
        Over.prodLeftIsoPullback_inv_snd, pullback.map, pullback.lift_snd,
        Over.prodLeftIsoPullback_hom_snd_assoc, ← Over.comp_left, prod.map_snd]
  rw [hmap]
  let : IsOpenImmersion h := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    inferInstance inferInstance i.w.symm j.w.symm
  infer_instance

private theorem overProdMap_pointRange {U V X Y : CS} (i : U ⟶ X) (j : V ⟶ Y)
    (z : schemeComplexPoints (X ⨯ Y)) :
    z ∈ range (schemeComplexPoints.map (prod.map i j)) ↔
      schemeComplexPoints.map prod.fst z ∈ range (schemeComplexPoints.map i) ∧
      schemeComplexPoints.map prod.snd z ∈ range (schemeComplexPoints.map j) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨schemeComplexPoints.map prod.fst x, ?_⟩, ⟨schemeComplexPoints.map prod.snd x, ?_⟩⟩
    · change (x ≫ prod.fst) ≫ i = (x ≫ prod.map i j) ≫ prod.fst
      simp
    · change (x ≫ prod.snd) ≫ j = (x ≫ prod.map i j) ≫ prod.snd
      simp
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨prod.lift a b, ?_⟩
    change prod.lift a b ≫ prod.map i j = z
    change a ≫ i = z ≫ prod.fst at ha
    change b ≫ j = z ≫ prod.snd at hb
    apply prod.hom_ext
    · simpa using ha
    · simpa using hb

private abbrev COpen (p : IncidenceIndex → ℂ) : CS := affineSchemeOver ℂ (OrderedCurveRing p)
private abbrev EOpen (b : AuxiliaryCurve) : CS := affineSchemeOver ℂ (AuxiliaryOpenRing b)
private abbrev CCompact (p : IncidenceIndex → ℂ) (hp : Function.Injective p) : CS := compactPeriodOver .gaussian p hp

abbrev gaussianOrderedOpenScheme (p : IncidenceIndex → ℂ) : CS :=
  COpen p ⨯ (COpen p ⨯ (COpen p ⨯ (EOpen .E₀ ⨯ EOpen .E_g)))

abbrev gaussianCompactProductScheme (p : IncidenceIndex → ℂ) (hp : Function.Injective p) : CS :=
  CCompact p hp ⨯ (CCompact p hp ⨯ (CCompact p hp ⨯ (compactOver .E₀ ⨯ compactOver .E_g)))

private abbrev EPairRing := AuxiliaryOpenRing .E₀ ⊗[ℂ] AuxiliaryOpenRing .E_g
private abbrev OneCurvePairRing (p : IncidenceIndex → ℂ) := OrderedCurveRing p ⊗[ℂ] EPairRing
private abbrev TwoCurvePairRing (p : IncidenceIndex → ℂ) := OrderedCurveRing p ⊗[ℂ] OneCurvePairRing p

/-- The native tensor product scheme presents the ordered product of the
five stated affine charts, via the ordinary pullback isomorphisms. -/
def orderedAffineSchemeIso (p : IncidenceIndex → ℂ) :
    affineSchemeOver ℂ (OrderedAffineRing p) ≅ gaussianOrderedOpenScheme p :=
  (affineTensorSchemeIso (OrderedCurveRing p) (TwoCurvePairRing p)) ≪≫
    prod.mapIso (Iso.refl _) ((affineTensorSchemeIso (OrderedCurveRing p) (OneCurvePairRing p)) ≪≫
      prod.mapIso (Iso.refl _) ((affineTensorSchemeIso (OrderedCurveRing p) EPairRing) ≪≫
        prod.mapIso (Iso.refl _) (affineTensorSchemeIso (AuxiliaryOpenRing .E₀) (AuxiliaryOpenRing .E_g))))

private def orderedProductChartMap (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    gaussianOrderedOpenScheme p ⟶ gaussianCompactProductScheme p hp :=
  prod.map (compactPeriodUnbranchedOpenOver .gaussian p hp)
    (prod.map (compactPeriodUnbranchedOpenOver .gaussian p hp)
      (prod.map (compactPeriodUnbranchedOpenOver .gaussian p hp)
        (prod.map (auxiliaryUnmarkedChartOver .E₀) (auxiliaryUnmarkedChartOver .E_g))))

/-- The marked affine scheme itself is an open subscheme of the native
compact product. -/
def gaussianOrderedAffineChartOpen (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    affineSchemeOver ℂ (OrderedAffineRing p) ⟶ gaussianCompactProductScheme p hp :=
  (orderedAffineSchemeIso p).hom ≫ orderedProductChartMap p hp

private theorem affineTensorSchemeIso_hom_point {A B : Type}
    [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (χ : affineComplexPoints (A ⊗[ℂ] B)) :
    affineSchemePointEquiv _ χ ≫ (affineTensorSchemeIso A B).hom =
      prod.lift
        (affineSchemePointEquiv A (χ.comp Algebra.TensorProduct.includeLeft))
        (affineSchemePointEquiv B (χ.comp Algebra.TensorProduct.includeRight)) := by
  apply prod.hom_ext
  · rw [Category.assoc, affineTensorSchemeIso_fst, prod.lift_fst]
    exact (affineSchemePointEquiv_comap
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B) χ).symm
  · rw [Category.assoc, affineTensorSchemeIso_snd, prod.lift_snd]
    exact (affineSchemePointEquiv_comap
      (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B) χ).symm

private theorem pointLift_map {U V X Y : CS} (i : U ⟶ X) (j : V ⟶ Y)
    (x : schemeComplexPoints U) (y : schemeComplexPoints V) :
    prod.lift x y ≫ prod.map i j = prod.lift (x ≫ i) (y ≫ j) := by
  apply prod.hom_ext <;> simp

set_option maxHeartbeats 1200000 in
private theorem orderedAffineSchemeIso_hom_point (p : IncidenceIndex → ℂ)
    (χ : affineComplexPoints (OrderedAffineRing p)) :
    affineSchemePointEquiv _ χ ≫ (orderedAffineSchemeIso p).hom =
      prod.lift (affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p 0)))
        (prod.lift (affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p 1)))
          (prod.lift (affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p 2)))
            (prod.lift (affineSchemePointEquiv _ (χ.comp (ellipticAffineInclusion p)))
              (affineSchemePointEquiv _ (χ.comp (gaussianAffineInclusion p)))))) := by
  unfold orderedAffineSchemeIso
  simp only [Iso.trans_hom, prod.mapIso_hom, Iso.refl_hom, ← Category.assoc,
    affineTensorSchemeIso_hom_point, pointLift_map, Category.comp_id]
  rfl

set_option maxHeartbeats 1200000 in
/-- An affine character maps to the ordinary compact point obtained
by restricting the character to each of the five original factors. -/
theorem gaussianOrderedAffineChartOpen_character (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (χ : affineComplexPoints (OrderedAffineRing p)) :
    let c (i : Fin 3) := affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p i)) ≫
      compactPeriodUnbranchedOpenOver .gaussian p hp
    let e₀ := affineSchemePointEquiv _ (χ.comp (ellipticAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E₀
    let e₁ := affineSchemePointEquiv _ (χ.comp (gaussianAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E_g
    schemeComplexPoints.map (gaussianOrderedAffineChartOpen p hp) (affineSchemePointEquiv _ χ) =
      prod.lift (c 0) (prod.lift (c 1) (prod.lift (c 2) (prod.lift e₀ e₁))) := by
  dsimp only
  change affineSchemePointEquiv _ χ ≫ ((orderedAffineSchemeIso p).hom ≫ orderedProductChartMap p hp) = _
  rw [← Category.assoc, orderedAffineSchemeIso_hom_point]
  simp only [orderedProductChartMap, pointLift_map]

/-- The first compact factor on the marked chart is obtained by
restricting the character to the first ordered curve ring. -/
theorem gaussianOrderedAffineChartOpen_fst (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    gaussianOrderedAffineChartOpen p hp ≫ prod.fst =
      affineAlgHomOverSpecEquiv ℂ (OrderedCurveRing p) (OrderedAffineRing p)
        (orderedCurveAffineInclusion p 0) ≫ compactPeriodUnbranchedOpenOver .gaussian p hp := by
  unfold gaussianOrderedAffineChartOpen orderedProductChartMap orderedAffineSchemeIso
  simp only [Iso.trans_hom,prod.mapIso_hom,Iso.refl_hom,Category.assoc,prod.map_fst,
    prod.map_fst_assoc,Category.id_comp]
  erw [affineTensorSchemeIso_fst_assoc]
  rfl

instance gaussianOrderedAffineChartOpen_isOpenImmersion (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    IsOpenImmersion (gaussianOrderedAffineChartOpen p hp).left := by
  let i := compactPeriodUnbranchedOpenOver .gaussian p hp
  let j := auxiliaryUnmarkedChartOver .E₀
  let k := auxiliaryUnmarkedChartOver .E_g
  let : IsOpenImmersion (prod.map j k).left := overProdMap_isOpenImmersion j k
  let : IsOpenImmersion (prod.map i (prod.map j k)).left := overProdMap_isOpenImmersion i _
  let : IsOpenImmersion (prod.map i (prod.map i (prod.map j k))).left := overProdMap_isOpenImmersion i _
  let : IsOpenImmersion (prod.map i (prod.map i (prod.map i (prod.map j k)))).left := overProdMap_isOpenImmersion i _
  let : IsIso (orderedAffineSchemeIso p).hom.left :=
    ((Over.forget _).mapIso (orderedAffineSchemeIso p)).isIso_hom
  change IsOpenImmersion ((orderedAffineSchemeIso p).hom.left ≫
    (prod.map i (prod.map i (prod.map i (prod.map j k)))).left)
  infer_instance

/-- The five ordinary points read from the actual product scheme projections. -/
def gaussianCompactProductPoint (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (x : schemeComplexPoints (gaussianCompactProductScheme p hp)) : CompactOrderedProduct p hp :=
  let x₁ := schemeComplexPoints.map prod.snd x
  let x₂ := schemeComplexPoints.map prod.snd x₁
  let x₃ := schemeComplexPoints.map prod.snd x₂
  (![schemeComplexPoints.map prod.fst x, schemeComplexPoints.map prod.fst x₁, schemeComplexPoints.map prod.fst x₂],
    schemeComplexPoints.map prod.fst x₃, schemeComplexPoints.map prod.snd x₃)

/-- The ordinary point image of the actual algebraic open is exactly the
unmarked locus detected by the five native product projections. -/
theorem gaussianOrderedAffineChartOpen_pointRange_iff (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (x : schemeComplexPoints (gaussianCompactProductScheme p hp)) :
    x ∈ range (schemeComplexPoints.map (gaussianOrderedAffineChartOpen p hp)) ↔
      gaussianCompactProductPoint p hp x ∈ range (compactOrderedInclusion p hp) := by
  let e := orderedAffineSchemeIso p
  have h : range (schemeComplexPoints.map (gaussianOrderedAffineChartOpen p hp)) =
      range (schemeComplexPoints.map (orderedProductChartMap p hp)) := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨schemeComplexPoints.map e.hom u, Category.assoc _ _ _⟩
    · rintro ⟨u, rfl⟩
      refine ⟨schemeComplexPoints.map e.inv u, ?_⟩
      change (u ≫ e.inv) ≫ e.hom ≫ orderedProductChartMap p hp = u ≫ orderedProductChartMap p hp
      rw [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h, compactOrderedInclusion_mem_range]
  unfold orderedProductChartMap
  simp only [overProdMap_pointRange, compactPeriodUnbranchedPointMap_range, auxiliaryUnmarkedChartOver_pointRange,
    gaussianCompactProductPoint]
  constructor
  · rintro ⟨h₀, h₁, h₂, he, hg⟩
    refine ⟨?_, he, hg⟩
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨h, he, hg⟩
    exact ⟨h 0, h 1, h 2, he, hg⟩

#print axioms orderedAffineSchemeIso
#print axioms gaussianOrderedAffineChartOpen_isOpenImmersion
#print axioms gaussianOrderedAffineChartOpen_character
#print axioms gaussianOrderedAffineChartOpen_pointRange_iff

end

end MumfordUpstream.GaussianAuxiliaryCurves
