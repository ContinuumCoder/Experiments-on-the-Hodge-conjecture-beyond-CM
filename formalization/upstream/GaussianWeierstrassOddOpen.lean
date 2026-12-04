import MumfordUpstream.GaussianWeierstrassOrbitTrace
import OAI.AlgebraicTopology.Cohomology.Singular.Functor

/-! The covering sign on the whole affine Gaussian quotient and its
compatibility with the ordered product and the orbit action. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open Mumford.Cubic Mumford.GaussianInvariantField
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianBoundaryParameter
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 5500

variable (p : IncidenceIndex → ℂ)

private abbrev A := OrderedAffineRing p
private abbrev B := WeierstrassOpenRing p
private abbrev E := weierstrassEquation p

private def rawOddAlgHom : WeierstrassRing p →ₐ[ℂ] WeierstrassRing p :=
  AdjoinRoot.liftAlgHom (E p) (AdjoinRoot.ofAlgHom ℂ (E p)) (-AdjoinRoot.root (E p)) (by
    let x := (MvPolynomial.X 4 : WeierstrassBase)
    let s := (MvPolynomial.X 3 : WeierstrassBase)
    let d := x ^ 3 + (incidenceProduct p * (s ^ 3 * (s - 1) ^ 3)) * x
    have h : AdjoinRoot.mk (E p) (X ^ 2 - C d) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
    change ((X : WeierstrassBase[X]) ^ 2 - C d).eval₂ (AdjoinRoot.of (E p))
      (-AdjoinRoot.root (E p)) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq]
    exact h)

private theorem rawOddAlgHom_denominator :
    rawOddAlgHom p (weierstrassDenominator p) = weierstrassDenominator p := by
  rw [rawOddAlgHom]
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ _

private theorem rawOddAlgHom_root :
    rawOddAlgHom p (AdjoinRoot.root (E p)) = -AdjoinRoot.root (E p) := by
  unfold rawOddAlgHom
  rw [AdjoinRoot.liftAlgHom_root]

def gaussianWeierstrassOddAlgHom : B p →ₐ[ℂ] B p := by
  let g := (Algebra.algHom ℂ (WeierstrassRing p) (B p)).comp (rawOddAlgHom p)
  have hg : IsUnit (g (weierstrassDenominator p)) := by
    change IsUnit (algebraMap (WeierstrassRing p) (B p) (rawOddAlgHom p (weierstrassDenominator p)))
    rw [rawOddAlgHom_denominator]
    exact IsLocalization.Away.algebraMap_isUnit (S := B p) _
  exact IsLocalization.Away.liftAlgHom (weierstrassDenominator p) hg

private theorem gaussianWeierstrassOddAlgHom_onRaw (w : WeierstrassRing p) :
    gaussianWeierstrassOddAlgHom p (algebraMap (WeierstrassRing p) (B p) w) =
      algebraMap (WeierstrassRing p) (B p) (rawOddAlgHom p w) := by
  rw [gaussianWeierstrassOddAlgHom, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem gaussianWeierstrassOddAlgHom_base (d : WeierstrassBase) :
    gaussianWeierstrassOddAlgHom p (openBase p d) = openBase p d := by
  change gaussianWeierstrassOddAlgHom p
      (algebraMap (WeierstrassRing p) (B p) (AdjoinRoot.of (E p) d)) = _
  rw [gaussianWeierstrassOddAlgHom_onRaw, rawOddAlgHom, AdjoinRoot.liftAlgHom_of]
  rfl

theorem gaussianWeierstrassOddAlgHom_root :
    gaussianWeierstrassOddAlgHom p (openRoot p) =
      algebraMap (WeierstrassRing p) (B p) (-AdjoinRoot.root (E p)) := by
  let root : WeierstrassRing p := AdjoinRoot.root (E p)
  let j : WeierstrassRing p →+* B p := algebraMap (WeierstrassRing p) (B p)
  have h : gaussianWeierstrassOddAlgHom p (j root) = j (rawOddAlgHom p root) :=
    gaussianWeierstrassOddAlgHom_onRaw p root
  exact h.trans (congrArg j (rawOddAlgHom_root p))

theorem gaussianWeierstrassOddAlgHom_sq :
    (gaussianWeierstrassOddAlgHom p).comp (gaussianWeierstrassOddAlgHom p) = AlgHom.id ℂ (B p) := by
  apply targetCharacter_ext p
  · intro i
    simp only [AlgHom.comp_apply, gaussianWeierstrassOddAlgHom_base, AlgHom.id_apply]
  · simp only [AlgHom.comp_apply, gaussianWeierstrassOddAlgHom_root, AlgHom.id_apply]
    rw [gaussianWeierstrassOddAlgHom_onRaw, map_neg, rawOddAlgHom_root, neg_neg]
    rfl

/-- The actual sign morphism of the affine Weierstrass scheme. -/
def gaussianWeierstrassOddOpen :
    affineSchemeOver ℂ (B p) ⟶ affineSchemeOver ℂ (B p) :=
  affineAlgHomOverSpecEquiv ℂ _ _ (gaussianWeierstrassOddAlgHom p)

theorem gaussianWeierstrassOddOpen_sq :
    gaussianWeierstrassOddOpen p ≫ gaussianWeierstrassOddOpen p = 𝟙 _ := by
  apply Over.OverMorphism.ext
  simp only [gaussianWeierstrassOddOpen, Over.comp_left, affineAlgHomOverSpecEquiv_left,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h := congrArg AlgHom.toRingHom (gaussianWeierstrassOddAlgHom_sq p)
  change Spec.map (CommRingCat.ofHom ((gaussianWeierstrassOddAlgHom p).comp
    (gaussianWeierstrassOddAlgHom p)).toRingHom) = 𝟙 _
  rw [h]
  change Spec.map (𝟙 (CommRingCat.of (B p))) = 𝟙 _
  simp

theorem gaussianWeierstrassOdd_parameterUnit :
    gaussianWeierstrassOddAlgHom p (weierstrassParameterUnit p : B p) = weierstrassParameterUnit p := by
  let d := firstIncidenceProduct p * (MvPolynomial.X 3 : WeierstrassBase) ^ 2 * (MvPolynomial.X 3 - 1)
  have h := congrArg (gaussianWeierstrassOddAlgHom p) (weierstrassParameterUnit_mul_denominator p)
  change gaussianWeierstrassOddAlgHom p ((weierstrassParameterUnit p : B p) * openBase p d) =
    gaussianWeierstrassOddAlgHom p (openBase p (MvPolynomial.X 4)) at h
  rw [map_mul, gaussianWeierstrassOddAlgHom_base, gaussianWeierstrassOddAlgHom_base] at h
  have hdu : IsUnit (openBase p d) := by
    have he : (weierstrassParameterUnit p : B p) * openBase p d = (weierstrassXUnit p : B p) :=
      weierstrassParameterUnit_mul_denominator p
    exact isUnit_of_mul_isUnit_right (he.symm ▸ (weierstrassXUnit p).isUnit)
  exact (mul_right_cancel₀ hdu.ne_zero (h.trans (weierstrassParameterUnit_mul_denominator p).symm))

theorem gaussianWeierstrassOddOpen_over_parameter :
    gaussianWeierstrassOddOpen p ≫ gaussianWeierstrassParameter p =
      gaussianWeierstrassParameter p := by
  unfold gaussianWeierstrassOddOpen gaussianWeierstrassParameter
  rw [unitParameterMorphism_eq_finite, ← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, affineAlgHomOverSpecEquiv_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : ℂ[X] →+* B p => Spec.map (CommRingCat.ofHom f))
  change ((gaussianWeierstrassOddAlgHom p).comp
      (Polynomial.aeval (↑(weierstrassParameterUnit p) : B p))).toRingHom =
    (Polynomial.aeval (↑(weierstrassParameterUnit p) : B p)).toRingHom
  congr 1
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, Polynomial.aeval_X]
  exact gaussianWeierstrassOdd_parameterUnit p

/-- The same sign on each actual fixed-parameter branch-free fibre. -/
def gaussianWeierstrassFixedOdd (c : schemeComplexPoints compactPeriodParameterLine) :
    pullback (gaussianWeierstrassParameter p) c ⟶ pullback (gaussianWeierstrassParameter p) c :=
  pullback.map _ _ _ _ (gaussianWeierstrassOddOpen p) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (gaussianWeierstrassOddOpen_over_parameter p).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem gaussianWeierstrassFixedOdd_sq (c : schemeComplexPoints compactPeriodParameterLine) :
    gaussianWeierstrassFixedOdd p c ≫ gaussianWeierstrassFixedOdd p c = 𝟙 _ := by
  let a := pullback.fst (gaussianWeierstrassParameter p) c
  let b := pullback.snd (gaussianWeierstrassParameter p) c
  let τ := gaussianWeierstrassFixedOdd p c
  have ha : τ ≫ a = a ≫ gaussianWeierstrassOddOpen p := pullback.lift_fst _ _ _
  have hb : τ ≫ b = b := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  apply pullback.hom_ext
  · change (τ ≫ τ) ≫ a = 𝟙 _ ≫ a
    rw [Category.assoc, ha, ← Category.assoc, ha, Category.assoc, gaussianWeierstrassOddOpen_sq,
      Category.comp_id, Category.id_comp]
  · change (τ ≫ τ) ≫ b = 𝟙 _ ≫ b
    rw [Category.assoc, hb, hb, Category.id_comp]

private def orderedOdd (a : OrderedOpen p) : OrderedOpen p :=
  (a.1, ⟨(a.2.1.val.1, -a.2.1.val.2), a.2.1.property.1, by rw [neg_sq]; exact a.2.1.property.2⟩, a.2.2)

private theorem continuous_orderedOdd : Continuous (orderedOdd p) := by
  apply Continuous.prodMk continuous_fst
  apply Continuous.prodMk _ (continuous_snd.comp continuous_snd)
  apply Continuous.subtype_mk
  have h : Continuous (fun a : OrderedOpen p => a.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  exact h.fst.prodMk h.snd.neg

private theorem orderedOdd_involutive : Function.Involutive (orderedOdd p) := by
  intro a
  refine Prod.ext rfl (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl)
  exact neg_neg _

private def orderedOddHomeomorph : OrderedOpen p ≃ₜ OrderedOpen p where
  toEquiv := (orderedOdd_involutive p).toPerm (orderedOdd p)
  continuous_toFun := continuous_orderedOdd p
  continuous_invFun := continuous_orderedOdd p

/-- On the ordered product the sign is the involution on the original
auxiliary elliptic factor. -/
def gaussianOrderedOdd : gaussianOrderedTop p ≃ₜ gaussianOrderedTop p :=
  (gaussianOrderedTopChart p).trans ((orderedOddHomeomorph p).trans (gaussianOrderedTopChart p).symm)

private theorem orderedOdd_comm_rotation (g : OrderedRotations) (a : OrderedOpen p) :
    orderedOdd p (rotatedPoint a g.1 g.2) = rotatedPoint (orderedOdd p a) g.1 g.2 := by
  refine Prod.ext rfl (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl)
  exact (mul_neg _ _).symm

theorem gaussianOrderedOdd_comm_rotation (g : OrderedRotations) (a : gaussianOrderedTop p) :
    gaussianOrderedOdd p (gaussianRotation p g a) = gaussianRotation p g (gaussianOrderedOdd p a) := by
  let e := gaussianOrderedTopChart p
  change e.symm (orderedOdd p (e (e.symm (rotatedPoint (e a) g.1 g.2)))) =
    e.symm (rotatedPoint (e (e.symm (orderedOdd p (e a)))) g.1 g.2)
  rw [e.apply_symm_apply, e.apply_symm_apply, orderedOdd_comm_rotation]

/-- The affine quotient intertwines the actual signs. -/
theorem gaussianWeierstrassOddOpen_equivariant (a : gaussianOrderedTop p) :
    schemeComplexPoints.map (gaussianWeierstrassOddOpen p) (gaussianWeierstrassTopMap p a) =
      gaussianWeierstrassTopMap p (gaussianOrderedOdd p a) := by
  let e := affineSchemePointEquiv (A p)
  let x := e.symm a
  let x' := e.symm (gaussianOrderedOdd p a)
  have h : orderedPointOfCharacter p x' = orderedOdd p (orderedPointOfCharacter p x) := by
    change gaussianOrderedTopChart p (gaussianOrderedOdd p a) =
      orderedOdd p (gaussianOrderedTopChart p a)
    let e' := gaussianOrderedTopChart p
    exact e'.apply_symm_apply _
  have he : (x.comp (weierstrassOpenMapAlgHom p)).comp (gaussianWeierstrassOddAlgHom p) =
      x'.comp (weierstrassOpenMapAlgHom p) := by
    apply targetCharacter_ext p
    · intro i
      simp only [AlgHom.comp_apply, gaussianWeierstrassOddAlgHom_base]
      have h₀ := congrFun (eval_baseCoordinates p x) i
      have h₁ := congrFun (eval_baseCoordinates p x') i
      exact h₀.trans ((congrArg (fun z => orderedWeierstrassCoordinates p z i) h).symm.trans h₁.symm)
    · let F₀ : WeierstrassRing p →ₐ[ℂ] ℂ :=
        ((x.comp (weierstrassOpenMapAlgHom p)).comp (Algebra.algHom ℂ (WeierstrassRing p) (B p)))
      have hy : x (weierstrassOpenMapAlgHom p (gaussianWeierstrassOddAlgHom p (openRoot p))) =
          -x (weierstrassOpenMapAlgHom p (openRoot p)) := by
        rw [gaussianWeierstrassOddAlgHom_root]
        exact F₀.map_neg (AdjoinRoot.root (E p))
      simp only [AlgHom.comp_apply, hy, weierstrassOpenMap_root, eval_y, h]
      change -(rootProduct (coveringRoots (orderedPointOfCharacter p x)) ^ 3 *
          (orderedPointOfCharacter p x).2.1.val.2) =
        rootProduct (coveringRoots (orderedPointOfCharacter p x)) ^ 3 *
          -(orderedPointOfCharacter p x).2.1.val.2
      exact (mul_neg _ _).symm
  change (a ≫ gaussianWeierstrassOpenMap p) ≫ gaussianWeierstrassOddOpen p =
    gaussianOrderedOdd p a ≫ gaussianWeierstrassOpenMap p
  calc
    _ = (e x ≫ gaussianWeierstrassOpenMap p) ≫ gaussianWeierstrassOddOpen p :=
      congrArg (fun a => (a ≫ gaussianWeierstrassOpenMap p) ≫ gaussianWeierstrassOddOpen p)
        (e.apply_symm_apply _).symm
    _ = e x' ≫ gaussianWeierstrassOpenMap p := by
      change ((affineSchemePointEquiv _ x ≫ _) ≫ _) = affineSchemePointEquiv _ x' ≫ _
      rw [gaussianWeierstrassOpenMap, gaussianWeierstrassOddOpen, ← affineSchemePointEquiv_comap,
        ← affineSchemePointEquiv_comap, ← affineSchemePointEquiv_comap]
      exact congrArg (affineSchemePointEquiv (B p)) he
    _ = _ := congrArg (· ≫ gaussianWeierstrassOpenMap p) (e.apply_symm_apply _)

#print axioms gaussianWeierstrassOddOpen_sq
#print axioms gaussianWeierstrassOddOpen_over_parameter
#print axioms gaussianWeierstrassFixedOdd_sq
#print axioms gaussianWeierstrassOddOpen_equivariant
#print axioms gaussianOrderedOdd_comm_rotation

end

end MumfordUpstream.GaussianWeierstrassScheme
