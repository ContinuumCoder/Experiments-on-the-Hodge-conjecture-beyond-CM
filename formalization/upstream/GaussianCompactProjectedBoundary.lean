import MumfordUpstream.GaussianCompactGraphProjective
import MumfordUpstream.GaussianNativeCurveProduct
import MumfordUpstream.GaussianAuxiliarySmoothProjective
import MumfordUpstream.CyclicPeriodDimension
import MumfordUpstream.NativeProjectiveProductCycles
import MumfordUpstream.BranchUnionSupport

/-! The branch-free restriction of the actual compact Gaussian product
detects the projected middle-degree class. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Mumford.Cubic Mumford.Betti Mumford.Coniveau Mumford.GeometricCorrespondences Mumford.QuaternionHodgeStructure
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 5500

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev C := compactPeriodVariety .gaussian p hp
private abbrev E := compactAuxiliaryVariety .E₀
private abbrev F := compactAuxiliaryVariety .E_g

abbrev gaussianCompactBettiProduct : Mumford.Betti.Variety :=
  nativeProduct (C p hp) (nativeProduct (C p hp) (nativeProduct (C p hp) (nativeProduct E F)))

private abbrev P := gaussianCompactBettiProduct p hp

theorem gaussianCompactBettiProduct_dimension : (P p hp).complexDimension = 5 := by
  simp only [P, gaussianCompactBettiProduct, nativeProduct_dim,
    C, E, F, compactPeriod_complexDimension, compactAuxiliary_complexDimension]

/-- The product used for its integral smooth projective presentation
identifies with the iterated product used in the compact graph. -/
def gaussianCompactBettiProductIso :
    (P p hp).toOver ≅ gaussianCompactProductScheme p hp :=
  gaussianNativeProductIso p hp

private abbrev U := affineSchemeOver ℂ (OrderedAffineRing p)

/-- The manuscript's ordered chart on the presentationally smooth product. -/
def gaussianCompactBettiOpen : U p ⟶ (P p hp).toOver :=
  gaussianOrderedAffineChartOpen p hp ≫ (gaussianCompactBettiProductIso p hp).inv

private structure MarkedCurveFactor
    (X : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase) where
  curve : Mumford.Betti.Variety
  projection : X ⟶ curve.toOver
  marks : Set curve.analyticSpace
  finite_marks : marks.Finite

private abbrev repeatedFactors (A B C : Mumford.Betti.Variety) : Fin 5 → Mumford.Betti.Variety :=
  ![A,A,A,B,C]

private abbrev repeatedProduct (A B C : Mumford.Betti.Variety) :=
  curveOrderedProductScheme (repeatedFactors A B C)

private def markedRepeatedProduct (A B C : Mumford.Betti.Variety)
    (S : Set A.analyticSpace) (T : Set B.analyticSpace) (U : Set C.analyticSpace)
    (hS : S.Finite) (hT : T.Finite) (hU : U.Finite) (i : Fin 5) :
    MarkedCurveFactor (repeatedProduct A B C) :=
  let c (f : repeatedProduct A B C ⟶ A.toOver) :
      MarkedCurveFactor (repeatedProduct A B C) := ⟨A,f,S,hS⟩
  ![c prod.fst, c (prod.snd ≫ prod.fst), c (prod.snd ≫ prod.snd ≫ prod.fst),
    ⟨B,prod.snd ≫ prod.snd ≫ prod.snd ≫ prod.fst,T,hT⟩,
    ⟨C,prod.snd ≫ prod.snd ≫ prod.snd ≫ prod.snd,U,hU⟩] i

private theorem markedRepeatedProduct_curve (A B C : Mumford.Betti.Variety)
    (S : Set A.analyticSpace) (T : Set B.analyticSpace) (U : Set C.analyticSpace)
    (hS : S.Finite) (hT : T.Finite) (hU : U.Finite) (i : Fin 5) :
    (markedRepeatedProduct A B C S T U hS hT hU i).curve = repeatedFactors A B C i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 2000000 in
private theorem markedRepeatedProduct_projection (A B C : Mumford.Betti.Variety)
    (S : Set A.analyticSpace) (T : Set B.analyticSpace) (U : Set C.analyticSpace)
    (hS : S.Finite) (hT : T.Finite) (hU : U.Finite) (i : Fin 5) :
    (markedRepeatedProduct A B C S T U hS hT hU i).projection ≫
      eqToHom (congrArg (fun W : Mumford.Betti.Variety => W.toOver)
        (markedRepeatedProduct_curve A B C S T U hS hT hU i)) =
      curveOrderedProductProjection (repeatedFactors A B C) i := by
  fin_cases i <;> simp only [eqToHom_refl,Category.comp_id] <;> rfl

private theorem ellipticMarks_finite (a : AuxiliaryCurve) : (CompactUnmarkedSet a)ᶜ.Finite := by
  rw [CompactUnmarkedSet, compl_compl]
  exact finite_auxiliaryMarks a

private def markedProductFactor (i : Fin 5) : MarkedCurveFactor (gaussianCompactProductScheme p hp) :=
  markedRepeatedProduct (C p hp) E F (compactPeriodUnbranchedPointSet .gaussian p hp)ᶜ
    (CompactUnmarkedSet .E₀)ᶜ (CompactUnmarkedSet .E_g)ᶜ (compactPeriodUnbranchedPointSet_complement_finite .gaussian p hp)
    (ellipticMarks_finite .E₀) (ellipticMarks_finite .E_g) i

def gaussianCompactFactor (i : Fin 5) : Mumford.Betti.Variety := (markedProductFactor p hp i).curve

private def rawFactorProjection (i : Fin 5) :
    gaussianCompactProductScheme p hp ⟶ (gaussianCompactFactor p hp i).toOver :=
  (markedProductFactor p hp i).projection

def gaussianCompactFactorProjection (i : Fin 5) :
    (P p hp).toOver ⟶ (gaussianCompactFactor p hp i).toOver :=
  (gaussianCompactBettiProductIso p hp).hom ≫ rawFactorProjection p hp i

theorem gaussianCompactFactors_eq_auxiliary (i : Fin 5) :
    gaussianCompactFactor p hp i = auxiliaryCurveFactors (C p hp) gaussianEllipticFactor i := by
  exact markedRepeatedProduct_curve (C p hp) E F _ _ _ _ _ _ i

private theorem rawFactorProjection_eq_compactProjection (i : Fin 5) :
    rawFactorProjection p hp i ≫
      eqToHom (congrArg (fun W : Mumford.Betti.Variety => W.toOver)
        (gaussianCompactFactors_eq_auxiliary p hp i)) =
    gaussianCompactProjection p hp i := by
  unfold gaussianCompactProjection
  rw [eqToHom_refl,Category.id_comp]
  change _ = curveOrderedProductProjection (repeatedFactors (C p hp) E F) i
  exact markedRepeatedProduct_projection (C p hp) E F (compactPeriodUnbranchedPointSet .gaussian p hp)ᶜ
      (CompactUnmarkedSet .E₀)ᶜ (CompactUnmarkedSet .E_g)ᶜ (compactPeriodUnbranchedPointSet_complement_finite .gaussian p hp)
      (ellipticMarks_finite .E₀) (ellipticMarks_finite .E_g) i

theorem gaussianCompactFactorProjection_eq_curveFactorProjection'
    (i : Fin 5) :
    gaussianCompactFactorProjection p hp i ≫
      eqToHom (congrArg (fun W : Mumford.Betti.Variety => W.toOver)
        (gaussianCompactFactors_eq_auxiliary p hp i)) =
      curveFactorProjection (auxiliaryCurveFactors (C p hp) gaussianEllipticFactor) i := by
  unfold gaussianCompactFactorProjection
  rw [Category.assoc,rawFactorProjection_eq_compactProjection]
  exact gaussianNativeProductIso_projection p hp i

def gaussianCompactFactorMarks (i : Fin 5) : Set (gaussianCompactFactor p hp i).analyticSpace :=
  (markedProductFactor p hp i).marks

theorem gaussianCompactFactorMarks_finite (i : Fin 5) :
    (gaussianCompactFactorMarks p hp i).Finite := (markedProductFactor p hp i).finite_marks

private theorem gaussianCompactOpen_pointRange (x : (P p hp).analyticSpace) :
    x ∈ Set.range (schemeComplexPoints.map (gaussianCompactBettiOpen p hp)) ↔
      schemeComplexPoints.map (gaussianCompactBettiProductIso p hp).hom x ∈
        Set.range (schemeComplexPoints.map (gaussianOrderedAffineChartOpen p hp)) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    change z ≫ gaussianOrderedAffineChartOpen p hp =
      (z ≫ gaussianCompactBettiOpen p hp) ≫ (gaussianCompactBettiProductIso p hp).hom
    simp [gaussianCompactBettiOpen, Category.assoc]
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change z ≫ gaussianOrderedAffineChartOpen p hp ≫ (gaussianCompactBettiProductIso p hp).inv = x
    change z ≫ gaussianOrderedAffineChartOpen p hp = x ≫ (gaussianCompactBettiProductIso p hp).hom at hz
    rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def isMarked {X : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
    (x : schemeComplexPoints X) (m : MarkedCurveFactor X) : Prop :=
  schemeComplexPoints.map m.projection x ∈ m.marks

set_option maxHeartbeats 2400000 in
private theorem markedRepeatedProduct_isMarked (A B C : Mumford.Betti.Variety)
    (S : Set A.analyticSpace) (T : Set B.analyticSpace) (U : Set C.analyticSpace)
    (hS : S.Finite) (hT : T.Finite) (hU : U.Finite)
    (x : schemeComplexPoints (repeatedProduct A B C)) (i : Fin 5) :
    let x₁ := schemeComplexPoints.map prod.snd x
    let x₂ := schemeComplexPoints.map prod.snd x₁
    let x₃ := schemeComplexPoints.map prod.snd x₂
    isMarked x (markedRepeatedProduct A B C S T U hS hT hU i) ↔
      ![schemeComplexPoints.map prod.fst x ∈ S,
        schemeComplexPoints.map prod.fst x₁ ∈ S,
        schemeComplexPoints.map prod.fst x₂ ∈ S,
        schemeComplexPoints.map prod.fst x₃ ∈ T,
        schemeComplexPoints.map prod.snd x₃ ∈ U] i := by
  fin_cases i <;> simp only [isMarked,markedRepeatedProduct,Matrix.cons_val_succ,Matrix.cons_val_zero,
    schemeComplexPoints.map_comp] <;> rfl

set_option maxHeartbeats 1200000 in
private theorem rawFactorProjection_marked (i : Fin 5)
    (x : schemeComplexPoints (gaussianCompactProductScheme p hp)) :
    let z := gaussianCompactProductPoint p hp x
    schemeComplexPoints.map (rawFactorProjection p hp i) x ∈ gaussianCompactFactorMarks p hp i ↔
      ![¬ z.1 0 ∈ compactPeriodUnbranchedPointSet .gaussian p hp,
        ¬ z.1 1 ∈ compactPeriodUnbranchedPointSet .gaussian p hp,
        ¬ z.1 2 ∈ compactPeriodUnbranchedPointSet .gaussian p hp,
        ¬ z.2.1 ∈ CompactUnmarkedSet .E₀,
        ¬ z.2.2 ∈ CompactUnmarkedSet .E_g] i := by
  change isMarked x (markedProductFactor p hp i) ↔ _
  exact markedRepeatedProduct_isMarked (C p hp) E F
    (compactPeriodUnbranchedPointSet .gaussian p hp)ᶜ (CompactUnmarkedSet .E₀)ᶜ (CompactUnmarkedSet .E_g)ᶜ
    (compactPeriodUnbranchedPointSet_complement_finite .gaussian p hp)
    (ellipticMarks_finite .E₀) (ellipticMarks_finite .E_g) x i

private theorem fiveMarks_complement (D : Fin 3 → Prop) (e f : Prop) :
    ¬ ((∀ i, D i) ∧ e ∧ f) ↔ ∃ i : Fin 5, ![¬ D 0, ¬ D 1, ¬ D 2, ¬ e, ¬ f] i := by
  classical
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ, Fin.exists_fin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, and_true, or_false]
  tauto

/-- The geometric complement of the ordered affine chart is exactly
the full union of the five marked coordinate boundaries. -/
theorem gaussianCompactBettiOpen_pointRange_complement :
    (Set.range (schemeComplexPoints.map (gaussianCompactBettiOpen p hp)))ᶜ =
      ⋃ i : Fin 5, (pointsMap (gaussianCompactFactorProjection p hp i)) ⁻¹'
        gaussianCompactFactorMarks p hp i := by
  classical
  ext x
  rw [Set.mem_compl_iff, gaussianCompactOpen_pointRange, gaussianOrderedAffineChartOpen_pointRange_iff,
    compactOrderedInclusion_mem_range, Set.mem_iUnion]
  let z := gaussianCompactProductPoint p hp (schemeComplexPoints.map (gaussianCompactBettiProductIso p hp).hom x)
  change ¬ ((∀ i, z.1 i ∈ compactPeriodUnbranchedPointSet .gaussian p hp) ∧
    z.2.1 ∈ CompactUnmarkedSet .E₀ ∧ z.2.2 ∈ CompactUnmarkedSet .E_g) ↔ _
  refine (fiveMarks_complement (fun i => z.1 i ∈ compactPeriodUnbranchedPointSet .gaussian p hp)
    (z.2.1 ∈ CompactUnmarkedSet .E₀) (z.2.2 ∈ CompactUnmarkedSet .E_g)).trans (exists_congr fun i => ?_)
  symm
  show x ∈ (pointsMap (gaussianCompactFactorProjection p hp i)) ⁻¹' gaussianCompactFactorMarks p hp i ↔ _
  change schemeComplexPoints.map ((gaussianCompactBettiProductIso p hp).hom ≫ rawFactorProjection p hp i) x
    ∈ gaussianCompactFactorMarks p hp i ↔ _
  rw [schemeComplexPoints.map_comp]
  exact rawFactorProjection_marked p hp i _

/-- Every compact middle-degree class that disappears on the actual
Gaussian ordered chart has zero projection to the selected component. -/
theorem gaussianCompactProjected_eq_zero_of_openRestriction
    (hd : 5 + 5 = 2 * (P p hp).complexDimension)
    (proj adjoint : Module.End ℚ ((P p hp).rationalCohomology 5))
    (hAdj : ∀ a b, pairing (P p hp) 5 5 hd (proj a) b = pairing (P p hp) 5 5 hd a (adjoint b))
    (hIm : ∀ b, adjoint b ∈ Submodule.span ℚ (Set.range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (a : (P p hp).rationalCohomology 5)
    (ha : RelativeSequence.subspaceCohomologyRestriction (ModuleCat.of ℚ ℚ)
      (TopCat.of (P p hp).analyticSpace) (Set.range (schemeComplexPoints.map (gaussianCompactBettiOpen p hp))) 5 a = 0) :
    proj a = 0 := by
  apply projectedSupported_eq_zero_of_branch_union (gaussianCompactFactor p hp)
    (gaussianCompactFactorProjection p hp) (gaussianCompactFactorMarks p hp)
    (gaussianCompactFactorMarks_finite p hp) hd proj adjoint hAdj hIm
  rw [← gaussianCompactBettiOpen_pointRange_complement, supportedCohomology_eq_ker,
    compl_compl, LinearMap.mem_ker]
  exact ha

#print axioms gaussianCompactBettiProductIso
#print axioms gaussianCompactBettiProduct_dimension
#print axioms gaussianCompactBettiOpen_pointRange_complement
#print axioms gaussianCompactProjected_eq_zero_of_openRestriction

end

end MumfordUpstream.GaussianAuxiliaryCurves
