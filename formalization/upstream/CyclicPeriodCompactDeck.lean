import MumfordUpstream.CyclicPeriodCompactCurve
import Mumford.CyclicPeriodDeck
import OAI.NumberTheory.PiExponent.Geometry.CurveGlobalMonomial

/-! The algebraic deck automorphism extends over both charts of the
proper normalized cyclic covering. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.PiExponent OAI.PiExponent.CurveZeroPole OAI.PiExponent.CurveNormalizationModel
open scoped RatFunc

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

section ParameterCurve

universe u
variable {F E : Type u} [Field F] [CharZero F] [Field E] [Algebra F E]
variable (f : E) (hf : Transcendental F f) [FiniteDimensional (IntermediateField.adjoin F {f}) E]

omit [CharZero F] in
private theorem genericPoint_over_projectiveLine :
    parameterCurveGenericPoint f hf ≫ parameterCurveProjection f hf =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval f).toRingHom) ≫ ProjectiveLine.chartMap F false := by
  let := parameterPolynomialAlgebra f hf
  rw [parameterCurveGenericPoint_eq_zeroChart,Category.assoc,zeroChart_projection,
    ← Category.assoc,parameterChartProjection,← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change algebraMap F[X] E x = Polynomial.aeval f x
  rw [parameterPolynomialAlgebra_map]

omit [CharZero F] in
private theorem genericPoint_fixed_projection (g : E ≃ₐ[F] E) (hg : g f = f) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ parameterCurveGenericPoint f hf ≫
      parameterCurveProjection f hf = parameterCurveGenericPoint f hf ≫ parameterCurveProjection f hf := by
  rw [genericPoint_over_projectiveLine,← Category.assoc,← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change g (Polynomial.aeval f (C a)) = Polynomial.aeval f (C a)
    simp
  · change g (Polynomial.aeval f X) = Polynomial.aeval f X
    simpa using hg

private theorem exists_parameterCurve_extension_over_projectiveLine
    (g : E ≃ₐ[F] E) (hg : g f = f) :
    ∃ h : parameterCurve f hf ⟶ parameterCurve f hf,
      h ≫ parameterCurveProjection f hf = parameterCurveProjection f hf ∧
      parameterCurveGenericPoint f hf ≫ h =
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ parameterCurveGenericPoint f hf := by
  let C := parameterCurve f hf
  let π := parameterCurveProjection f hf
  let ξ := parameterCurveGenericPoint f hf
  let e := parameterCurveFunctionFieldEquiv f hf
  let eSpec : Spec (.of E) ≅ Spec C.functionField := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let a := Spec.map (CommRingCat.ofHom g.toRingHom)
  let η := eSpec.inv ≫ a ≫ ξ
  have hξ : ξ = eSpec.hom ≫ C.fromSpecStalk (genericPoint C) := rfl
  have hη : η ≫ π = C.fromSpecStalk (genericPoint C) ≫ π := by
    apply (cancel_epi eSpec.hom).mp
    change eSpec.hom ≫ (eSpec.inv ≫ a ≫ ξ) ≫ π = _
    rw [← Category.assoc,eSpec.hom_inv_id_assoc,Category.assoc]
    calc
      a ≫ ξ ≫ π = ξ ≫ π := genericPoint_fixed_projection f hf g hg
      _ = (eSpec.hom ≫ C.fromSpecStalk (genericPoint C)) ≫ π := by rw [hξ]
      _ = _ := Category.assoc _ _ _
  obtain ⟨h,hπ,hGen⟩ := CurveGlobalMonomial.exists_extension π π
    (parameterCurve_stalkDVR f hf) η hη
  refine ⟨h,hπ,?_⟩
  change ξ ≫ h = a ≫ ξ
  calc
    ξ ≫ h = eSpec.hom ≫ (C.fromSpecStalk (genericPoint C) ≫ h) := by rw [hξ,Category.assoc]
    _ = eSpec.hom ≫ (eSpec.inv ≫ a ≫ ξ) := by
      rw [show C.fromSpecStalk (genericPoint C) ≫ h = η from hGen]
    _ = _ := eSpec.hom_inv_id_assoc (a ≫ ξ)

/-- An automorphism of the extension field fixing the base parameter
induces an automorphism of the native proper normalization over `ℙ¹`. -/
theorem exists_parameterCurve_automorphism (g : E ≃ₐ[F] E) (hg : g f = f) :
    ∃ h : parameterCurve f hf ≅ parameterCurve f hf,
      h.hom ≫ parameterCurveProjection f hf = parameterCurveProjection f hf ∧
      parameterCurveGenericPoint f hf ≫ h.hom =
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ parameterCurveGenericPoint f hf := by
  let C := parameterCurve f hf
  let π := parameterCurveProjection f hf
  let ξ := parameterCurveGenericPoint f hf
  let e := parameterCurveFunctionFieldEquiv f hf
  let eSpec : Spec (.of E) ≅ Spec C.functionField := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let d : Spec (.of E) ≅ Spec (.of E) := Scheme.Spec.mapIso g.toRingEquiv.toCommRingCatIso.op
  have hgInv : g.symm f = f := (congrArg g.symm hg.symm).trans (g.symm_apply_apply f)
  obtain ⟨h,hπ,hGen⟩ := exists_parameterCurve_extension_over_projectiveLine f hf g hg
  obtain ⟨j,jπ,jGen⟩ := exists_parameterCurve_extension_over_projectiveLine f hf g.symm hgInv
  have : IsDominant (C.fromSpecStalk (genericPoint C)) :=
    CurveStalkGluing.isDominant_fromSpecFunctionField
  have : IsDominant ξ := by
    change IsDominant (eSpec.hom ≫ C.fromSpecStalk (genericPoint C))
    infer_instance
  have hj : h ≫ j = 𝟙 C := by
    apply ext_of_isDominant_of_isSeparated π _ ξ
    · change parameterCurveGenericPoint f hf ≫ (h ≫ j) = _
      rw [← Category.assoc,hGen,Category.assoc,jGen]
      exact (d.hom_inv_id_assoc ξ).trans (Category.comp_id ξ).symm
    · change (h ≫ j) ≫ parameterCurveProjection f hf = 𝟙 C ≫ parameterCurveProjection f hf
      simp only [Category.assoc,hπ,jπ,Category.id_comp]
  have jh : j ≫ h = 𝟙 C := by
    apply ext_of_isDominant_of_isSeparated π _ ξ
    · change parameterCurveGenericPoint f hf ≫ (j ≫ h) = _
      rw [← Category.assoc,jGen,Category.assoc,hGen]
      exact (d.inv_hom_id_assoc ξ).trans (Category.comp_id ξ).symm
    · change (j ≫ h) ≫ parameterCurveProjection f hf = 𝟙 C ≫ parameterCurveProjection f hf
      simp only [Category.assoc,hπ,jπ,Category.id_comp]
  exact ⟨⟨h,j,hj,jh⟩,hπ,hGen⟩

end ParameterCurve

/-- The generic point of the proper scheme, using the original Kummer
function field as its coordinate field. -/
def compactPeriodGenericPoint (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    Spec (.of (CurveField b p)) ⟶ compactPeriodCurve b p hp :=
  Spec.map (CommRingCat.ofHom (compactPeriodFunctionFieldEquiv b p hp).toRingHom) ≫
    (compactPeriodCurve b p hp).fromSpecStalk (genericPoint (compactPeriodCurve b p hp))

/-- The exact field action at the generic point is multiplication of the
covering coordinate by the specified complex root of unity. -/
def compactPeriodDeckField (b : CoverType) (p : IncidenceIndex → ℂ) (ζ : ℂ)
    (hζ : ζ^b.coverDegree = 1) : CurveField b p ≃ₐ[RatFunc ℂ] CurveField b p :=
  deck b p (algebraMap ℂ (RatFunc ℂ) ζ) (by rw [←map_pow,hζ,map_one])

theorem compactPeriodDeckField_coveringCoordinate (b : CoverType) (p : IncidenceIndex → ℂ) (ζ : ℂ)
    (hζ : ζ^b.coverDegree = 1) :
    compactPeriodDeckField b p ζ hζ (coveringCoordinate b p) =
      algebraMap ℂ (CurveField b p) ζ * coveringCoordinate b p := by
  rw [compactPeriodDeckField,deck_coveringCoordinate,IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (CurveField b p)]

set_option backward.isDefEq.respectTransparency true in
/-- The actual cyclic deck automorphism acts on the proper algebraic
normalization, fixing the projection to the projective line. -/
theorem exists_compactPeriod_deck (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    ∃ g : compactPeriodCurve b p hp ≅ compactPeriodCurve b p hp,
      g.hom ≫ compactPeriodProjection b p hp = compactPeriodProjection b p hp ∧
      compactPeriodGenericPoint b p hp ≫ g.hom =
        Spec.map (CommRingCat.ofHom (compactPeriodDeckField b p ζ hζ).toRingHom) ≫ compactPeriodGenericPoint b p hp := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let f := parameter b p
  have hf : Transcendental ℂ f := parameter_transcendental b p
  let g : CurveField b p ≃ₐ[ℂ] CurveField b p :=
    (compactPeriodDeckField b p ζ hζ).restrictScalars ℂ
  have hg : g f = f := (compactPeriodDeckField b p ζ hζ).commutes RatFunc.X
  obtain ⟨d, hd, hξ⟩ := exists_parameterCurve_automorphism f hf g hg
  exact ⟨d, hd, hξ⟩

#print axioms exists_parameterCurve_automorphism
#print axioms compactPeriodDeckField_coveringCoordinate
#print axioms exists_compactPeriod_deck

end

end MumfordUpstream.CyclicPeriodCompactCurve
