import MumfordUpstream.CyclicPeriodCompactDeck
import Mumford.CyclicPeriodKaehler
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! The exact scheme automorphisms of the proper normalization form
the cyclic deck action with their specified field multipliers. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.PiExponent
open scoped RatFunc

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

theorem compactPeriodGenericPoint_isDominant :
    IsDominant (compactPeriodGenericPoint b p hp) := by
  let C := compactPeriodCurve b p hp
  let e := compactPeriodFunctionFieldEquiv b p hp
  let E : Spec (.of (CurveField b p)) ≅ Spec C.functionField := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have : IsDominant (C.fromSpecStalk (genericPoint C)) := CurveStalkGluing.isDominant_fromSpecFunctionField
  change IsDominant (E.hom ≫ C.fromSpecStalk (genericPoint C))
  infer_instance

theorem compactPeriod_hom_ext {g j : compactPeriodCurve b p hp ⟶ compactPeriodCurve b p hp}
    (hBase : g ≫ compactPeriodProjection b p hp = j ≫ compactPeriodProjection b p hp)
    (hGeneric : compactPeriodGenericPoint b p hp ≫ g = compactPeriodGenericPoint b p hp ≫ j) : g = j := by
  have : IsProper (compactPeriodProjection b p hp) := compactPeriodProjection_isProper b p hp
  have : IsDominant (compactPeriodGenericPoint b p hp) := compactPeriodGenericPoint_isDominant b p hp
  exact ext_of_isDominant_of_isSeparated (compactPeriodProjection b p hp) hBase _ hGeneric

def compactPeriodDeck (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) : compactPeriodCurve b p hp ≅ compactPeriodCurve b p hp :=
  (exists_compactPeriod_deck b p hp ζ hζ).choose

@[reassoc] theorem compactPeriodDeck_over (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    (compactPeriodDeck b p hp ζ hζ).hom ≫ compactPeriodProjection b p hp = compactPeriodProjection b p hp :=
  (exists_compactPeriod_deck b p hp ζ hζ).choose_spec.1

@[reassoc] theorem compactPeriodDeck_generic (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    compactPeriodGenericPoint b p hp ≫ (compactPeriodDeck b p hp ζ hζ).hom =
      Spec.map (CommRingCat.ofHom (compactPeriodDeckField b p ζ hζ).toRingHom) ≫ compactPeriodGenericPoint b p hp :=
  (exists_compactPeriod_deck b p hp ζ hζ).choose_spec.2

private theorem compactPeriodDeckField_one :
    (compactPeriodDeckField b p 1 (one_pow _)).toAlgHom = AlgHom.id (RatFunc ℂ) (CurveField b p) := by
  apply AdjoinRoot.algHom_ext
  change compactPeriodDeckField b p 1 _ (coveringCoordinate b p) = coveringCoordinate b p
  simp [compactPeriodDeckField_coveringCoordinate]

private theorem compactPeriodDeckField_mul (ζ ω : ℂ) (hζ : ζ^b.coverDegree = 1)
    (hω : ω^b.coverDegree = 1) :
    (compactPeriodDeckField b p ζ hζ).toAlgHom.comp (compactPeriodDeckField b p ω hω).toAlgHom =
      (compactPeriodDeckField b p (ζ*ω) (by rw [mul_pow,hζ,hω,one_mul])).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  let D := compactPeriodDeckField b p ζ hζ
  have hCoe (c : ℂ) : D (algebraMap ℂ (CurveField b p) c) = algebraMap ℂ (CurveField b p) c := by
    rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (CurveField b p)]
    exact D.commutes _
  change D (compactPeriodDeckField b p ω hω (coveringCoordinate b p)) =
    compactPeriodDeckField b p (ζ*ω) _ (coveringCoordinate b p)
  rw [compactPeriodDeckField_coveringCoordinate,compactPeriodDeckField_coveringCoordinate,map_mul,hCoe]
  change algebraMap ℂ (CurveField b p) ω *
      compactPeriodDeckField b p ζ hζ (coveringCoordinate b p) = _
  rw [compactPeriodDeckField_coveringCoordinate,map_mul]
  ring

theorem compactPeriodDeck_one : compactPeriodDeck b p hp 1 (one_pow _) = Iso.refl _ := by
  apply Iso.ext
  apply compactPeriod_hom_ext b p hp
  · change (compactPeriodDeck b p hp 1 _).hom ≫ compactPeriodProjection b p hp =
      𝟙 _ ≫ compactPeriodProjection b p hp
    simp only [compactPeriodDeck_over,Category.id_comp]
  · rw [compactPeriodDeck_generic]
    have h := congrArg AlgHom.toRingHom (compactPeriodDeckField_one b p)
    change (compactPeriodDeckField b p 1 (one_pow _)).toRingHom = RingHom.id _ at h
    change Spec.map (CommRingCat.ofHom ((compactPeriodDeckField b p 1 (one_pow _)).toRingHom)) ≫ _ = _ ≫ 𝟙 _
    rw [h]
    simp

/-- Composition of regular automorphisms corresponds to multiplication of
the complex Kummer scalars. -/
theorem compactPeriodDeck_trans (ζ ω : ℂ) (hζ : ζ^b.coverDegree = 1) (hω : ω^b.coverDegree = 1) :
    (compactPeriodDeck b p hp ζ hζ).trans (compactPeriodDeck b p hp ω hω) =
      compactPeriodDeck b p hp (ζ*ω) (by rw [mul_pow,hζ,hω,one_mul]) := by
  apply Iso.ext
  change (compactPeriodDeck b p hp ζ hζ).hom ≫ (compactPeriodDeck b p hp ω hω).hom = _
  apply compactPeriod_hom_ext b p hp
  · simp only [Category.assoc,compactPeriodDeck_over]
  · rw [compactPeriodDeck_generic,← Category.assoc,compactPeriodDeck_generic,Category.assoc,
      compactPeriodDeck_generic,← Category.assoc,← Spec.map_comp]
    have h := congrArg AlgHom.toRingHom (compactPeriodDeckField_mul b p ζ ω hζ hω)
    rw [← CommRingCat.ofHom_comp]
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ compactPeriodGenericPoint b p hp) h

/-- The native root-of-unity group acts by algebraic automorphisms of the
proper covering curve. -/
def compactPeriodDeckAction : rootsOfUnity b.coverDegree ℂ →* Aut (compactPeriodCurve b p hp) where
  toFun ζ := Aut.of (compactPeriodDeck b p hp ((ζ : ℂˣ) : ℂ) ((mem_rootsOfUnity' _ _).mp ζ.property))
  map_one' := congrArg Aut.of (compactPeriodDeck_one b p hp)
  map_mul' ζ ω := by
    apply Aut.ext
    change compactPeriodDeck b p hp (((ζ*ω : rootsOfUnity b.coverDegree ℂ) : ℂˣ) : ℂ) _ =
      (compactPeriodDeck b p hp ((ω : ℂˣ) : ℂ) _).trans (compactPeriodDeck b p hp ((ζ : ℂˣ) : ℂ) _)
    have h := compactPeriodDeck_trans b p hp ((ω : ℂˣ) : ℂ) ((ζ : ℂˣ) : ℂ)
      ((mem_rootsOfUnity' _ _).mp ω.property) ((mem_rootsOfUnity' _ _).mp ζ.property)
    simpa only [Subgroup.coe_mul,Units.val_mul,mul_comm] using h.symm

theorem compactPeriodDeckAction_injective : Function.Injective (compactPeriodDeckAction b p hp) := by
  let C := compactPeriodCurve b p hp
  let e := compactPeriodFunctionFieldEquiv b p hp
  let E : Spec (.of (CurveField b p)) ≅ Spec C.functionField := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have : Mono (compactPeriodGenericPoint b p hp) := by
    change Mono (E.hom ≫ C.fromSpecStalk (genericPoint C))
    infer_instance
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  intro ζ ω he
  have hz : (((ζ : ℂˣ) : ℂ)^b.coverDegree) = 1 := (mem_rootsOfUnity' _ _).mp ζ.property
  have hw : (((ω : ℂˣ) : ℂ)^b.coverDegree) = 1 := (mem_rootsOfUnity' _ _).mp ω.property
  have hG := congrArg (fun h : Aut C => compactPeriodGenericPoint b p hp ≫ h.asIso.hom) he
  change compactPeriodGenericPoint b p hp ≫ (compactPeriodDeck b p hp _ hz).hom =
    compactPeriodGenericPoint b p hp ≫ (compactPeriodDeck b p hp _ hw).hom at hG
  rw [compactPeriodDeck_generic,compactPeriodDeck_generic] at hG
  have hR := Spec.map_injective ((cancel_mono (compactPeriodGenericPoint b p hp)).mp hG)
  have hY := congrArg (fun k : CommRingCat.of (CurveField b p) ⟶ CommRingCat.of (CurveField b p) =>
    k.hom (coveringCoordinate b p)) hR
  change compactPeriodDeckField b p ((ζ : ℂˣ) : ℂ) hz (coveringCoordinate b p) =
    compactPeriodDeckField b p ((ω : ℂˣ) : ℂ) hw (coveringCoordinate b p) at hY
  rw [compactPeriodDeckField_coveringCoordinate,compactPeriodDeckField_coveringCoordinate] at hY
  apply Subtype.ext
  apply Units.ext
  exact (algebraMap ℂ (CurveField b p)).injective (mul_right_cancel₀ (coveringCoordinate_ne_zero b p) hY)

#print axioms compactPeriodDeckAction
#print axioms compactPeriodDeckAction_injective

end

end MumfordUpstream.CyclicPeriodCompactCurve
