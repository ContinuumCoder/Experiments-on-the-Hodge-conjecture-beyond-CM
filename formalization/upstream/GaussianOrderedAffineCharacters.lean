import MumfordUpstream.GaussianWeierstrassAffineOrbits
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.LocalizationPointTopology

/-! The ordered coordinate description is an equivalence on the actual
complex characters of the five-fold tensor product. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open AlgebraicGeometry CategoryTheory Polynomial
open Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianBoundaryParameter
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 5000

private def auxiliaryCharacter (b : AuxiliaryCurve) (z : FinitePoint b)
    (h : (affinePointHomeomorph b).symm z (auxiliaryOpenDenominator b) ≠ 0) :
    affineComplexPoints (AuxiliaryOpenRing b) :=
  IsLocalization.Away.liftAlgHom (auxiliaryOpenDenominator b) (isUnit_iff_ne_zero.mpr h)

private theorem auxiliaryCharacter_onAffine (b : AuxiliaryCurve) (z : FinitePoint b)
    (h : (affinePointHomeomorph b).symm z (auxiliaryOpenDenominator b) ≠ 0) (w : AffineRing b) :
    auxiliaryCharacter b z h (openCoordinateMap b w) = (affinePointHomeomorph b).symm z w := by
  rw [auxiliaryCharacter, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private theorem auxiliaryCharacter_continuous (b : AuxiliaryCurve) {S : Type} [TopologicalSpace S]
    (z : S → FinitePoint b) (hz : Continuous z)
    (h : ∀ a, (affinePointHomeomorph b).symm (z a) (auxiliaryOpenDenominator b) ≠ 0) :
    Continuous (fun a => auxiliaryCharacter b (z a) (h a)) := by
  let d := auxiliaryOpenDenominator b
  let e := affineComplexPoints.localizationPointHomeomorph d
  let u (a : S) : affineComplexPoints.principalOpen d := ⟨(affinePointHomeomorph b).symm (z a), h a⟩
  have hu : Continuous u := ((affinePointHomeomorph b).symm.continuous.comp hz).subtype_mk _
  apply (e.symm.continuous.comp hu).congr
  intro a
  apply e.injective
  rw [Function.comp_apply, e.apply_symm_apply]
  apply Subtype.ext
  apply AlgHom.ext
  intro w
  exact (auxiliaryCharacter_onAffine b (z a) (h a) w).symm

private theorem auxiliaryCoordinates (b : AuxiliaryCurve) (z : FinitePoint b) :
    ((affinePointHomeomorph b).symm z (finiteParameterCoordinate b),
      (affinePointHomeomorph b).symm z (finiteRootCoordinate b)) = z.val :=
  congrArg Subtype.val ((affinePointHomeomorph b).apply_symm_apply z)

private def ellipticPoint (v : E₀Chart) : FinitePoint .E₀ :=
  ⟨v.val, by
    change v.1.2 ^ 2 = ((X : ℂ[X]) * (X ^ 2 + 1)).eval v.1.1
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_one]
    rw [v.property.2]
    ring⟩

private theorem ellipticCharacter_denominator (v : E₀Chart) :
    (affinePointHomeomorph .E₀).symm (ellipticPoint v) (auxiliaryOpenDenominator .E₀) ≠ 0 := by
  change (affinePointHomeomorph .E₀).symm (ellipticPoint v) (finiteParameterCoordinate .E₀) ≠ 0
  have he : (affinePointHomeomorph .E₀).symm (ellipticPoint v) (finiteParameterCoordinate .E₀) = v.val.1 :=
    congrArg Prod.fst (auxiliaryCoordinates .E₀ (ellipticPoint v))
  rw [he]
  exact v.property.1

private def gaussianPoint (v : EgChart) : FinitePoint .E_g := by
  let s := v.val.1
  let z := v.val.2
  have h₀ : s ≠ 0 := v.property.1
  have h₁ : s - 1 ≠ 0 := sub_ne_zero.mpr v.property.2.1
  have hz : z ^ 4 = s ^ 3 * (s - 1) ^ 3 := v.property.2.2
  refine ⟨(s, s * (s - 1) / z), ?_⟩
  change (s * (s - 1) / z) ^ 4 = ((X : ℂ[X]) * (X - 1)).eval s
  simp only [eval_mul, eval_sub, eval_X, eval_one]
  rw [div_pow, mul_pow, hz]
  field_simp [h₀, h₁]

private theorem gaussianPoint_continuous : Continuous gaussianPoint := by
  apply Continuous.subtype_mk
  have hv : Continuous (Subtype.val : EgChart → ℂ × ℂ) := continuous_subtype_val
  refine hv.fst.prodMk ((hv.fst.mul (hv.fst.sub continuous_const)).div hv.snd ?_)
  intro w
  intro he
  have hw := w.property.2.2
  rw [he, zero_pow (by decide : 4 ≠ 0)] at hw
  exact (mul_ne_zero (pow_ne_zero _ w.property.1)
    (pow_ne_zero _ (sub_ne_zero.mpr w.property.2.1))) hw.symm

private theorem gaussianCharacter_denominator (v : EgChart) :
    (affinePointHomeomorph .E_g).symm (gaussianPoint v) (auxiliaryOpenDenominator .E_g) ≠ 0 := by
  let f := (affinePointHomeomorph .E_g).symm (gaussianPoint v)
  have ht : f (finiteParameterCoordinate .E_g) = v.val.1 :=
    congrArg Prod.fst (auxiliaryCoordinates .E_g (gaussianPoint v))
  change f (finiteParameterCoordinate .E_g * (finiteParameterCoordinate .E_g - 1)) ≠ 0
  rw [map_mul, map_sub, map_one, ht]
  exact mul_ne_zero v.property.1 (sub_ne_zero.mpr v.property.2.1)

private def tensorCharacter {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : affineComplexPoints R) (g : affineComplexPoints S) : affineComplexPoints (R ⊗[ℂ] S) :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

@[simp] private theorem tensorCharacter_left {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : affineComplexPoints R) (g : affineComplexPoints S) (r : R) :
    tensorCharacter f g (r ⊗ₜ[ℂ] (1 : S)) = f r := by
  simp [tensorCharacter]

@[simp] private theorem tensorCharacter_right {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (f : affineComplexPoints R) (g : affineComplexPoints S) (s : S) :
    tensorCharacter f g ((1 : R) ⊗ₜ[ℂ] s) = g s := by
  simp [tensorCharacter]

private theorem tensorCharacter_continuous {R S X : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] [TopologicalSpace X]
    (f : X → affineComplexPoints R) (g : X → affineComplexPoints S)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => tensorCharacter (f x) (g x)) := by
  apply (affineComplexPoints.continuous_iff _).mpr
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero]
      exact continuous_const
  | tmul r s =>
      simp only [tensorCharacter, Algebra.TensorProduct.lift_tmul]
      exact ((affineComplexPoints.continuous_eval r).comp hf).mul
        ((affineComplexPoints.continuous_eval s).comp hg)
  | add z w hz hw =>
      simp only [map_add]
      exact hz.add hw

variable (p : IncidenceIndex → ℂ)

private abbrev T := OrderedAffineRing p

private def characterOfOrderedPoint (a : OrderedOpen p) : affineComplexPoints (T p) :=
  let f (i : Fin 3) := (unbranchedCoverAffineHomeomorph .gaussian p).symm (a.1 i)
  let e₀ := auxiliaryCharacter .E₀ (ellipticPoint a.2.1) (ellipticCharacter_denominator a.2.1)
  let eg := auxiliaryCharacter .E_g (gaussianPoint a.2.2) (gaussianCharacter_denominator a.2.2)
  tensorCharacter (f 0) (tensorCharacter (f 1) (tensorCharacter (f 2) (tensorCharacter e₀ eg)))

private theorem characterOfOrderedPoint_continuous : Continuous (characterOfOrderedPoint p) := by
  have hc (i : Fin 3) : Continuous (fun a : OrderedOpen p =>
      (unbranchedCoverAffineHomeomorph .gaussian p).symm (a.1 i)) :=
    (unbranchedCoverAffineHomeomorph .gaussian p).symm.continuous.comp
      ((continuous_apply i).comp continuous_fst)
  have h₀ : Continuous ellipticPoint := continuous_subtype_val.subtype_mk _
  have he₀ := auxiliaryCharacter_continuous .E₀ ellipticPoint h₀ ellipticCharacter_denominator
  have heg := auxiliaryCharacter_continuous .E_g gaussianPoint gaussianPoint_continuous
    gaussianCharacter_denominator
  unfold characterOfOrderedPoint
  exact tensorCharacter_continuous _ _ (hc 0) (tensorCharacter_continuous _ _ (hc 1)
    (tensorCharacter_continuous _ _ (hc 2) (tensorCharacter_continuous _ _
      (he₀.comp (continuous_fst.comp continuous_snd)) (heg.comp (continuous_snd.comp continuous_snd)))))

/-- Every ordered tuple in the stated charts is the tuple of a character
of the native affine Gaussian product. -/
private theorem characterOfOrderedPoint_rightInverse :
    Function.RightInverse (characterOfOrderedPoint p) (orderedPointOfCharacter p) := by
  rintro ⟨c, v, w⟩
  let f (i : Fin 3) := (unbranchedCoverAffineHomeomorph .gaussian p).symm (c i)
  let e₀ := auxiliaryCharacter .E₀ (ellipticPoint v) (ellipticCharacter_denominator v)
  let eg := auxiliaryCharacter .E_g (gaussianPoint w) (gaussianCharacter_denominator w)
  let φ := tensorCharacter e₀ eg
  let ψ := tensorCharacter (f 2) φ
  let θ := tensorCharacter (f 1) ψ
  let χ : affineComplexPoints (T p) := tensorCharacter (f 0) θ
  have hc (i : Fin 3) : χ.comp (orderedCurveAffineInclusion p i) = f i := by
    apply AlgHom.ext
    intro a
    fin_cases i
    · exact tensorCharacter_left _ _ _
    · change χ (1 ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] 1)) = f 1 a
      simp only [χ, θ, tensorCharacter_right, tensorCharacter_left]
    · change χ (1 ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] 1))) = f 2 a
      simp only [χ, θ, ψ, tensorCharacter_right, tensorCharacter_left]
  have he₀ (z : AuxiliaryOpenRing .E₀) : χ (ellipticAffineInclusion p z) = e₀ z := by
    change χ (1 ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] 1)))) = _
    simp only [χ, θ, ψ, φ, tensorCharacter_right, tensorCharacter_left]
  have heg (z : AuxiliaryOpenRing .E_g) : χ (gaussianAffineInclusion p z) = eg z := by
    change χ (1 ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] z)))) = _
    simp only [χ, θ, ψ, φ, tensorCharacter_right]
  have h₀ := auxiliaryCoordinates .E₀ (ellipticPoint v)
  have hg := auxiliaryCoordinates .E_g (gaussianPoint w)
  have hx : χ (sourceEllipticX p) = v.val.1 := by
    rw [sourceEllipticX, he₀]
    dsimp only [e₀]
    rw [auxiliaryCharacter_onAffine]
    exact congrArg Prod.fst h₀
  have hy : χ (sourceEllipticY p) = v.val.2 := by
    rw [sourceEllipticY, he₀]
    dsimp only [e₀]
    rw [auxiliaryCharacter_onAffine]
    exact congrArg Prod.snd h₀
  have hs : χ (sourceS p) = w.val.1 := by
    rw [sourceS, heg]
    dsimp only [eg]
    rw [auxiliaryCharacter_onAffine]
    exact congrArg Prod.fst hg
  have hu : χ (normalizedRoot p) = w.val.1 * (w.val.1 - 1) / w.val.2 := by
    rw [normalizedRoot, heg]
    dsimp only [eg]
    rw [auxiliaryCharacter_onAffine]
    exact congrArg Prod.snd hg
  have hz : χ (sourceOriginalRoot p : T p) = w.val.2 := by
    have h := congrArg (fun u : (T p)ˣ => χ ↑u) (sourceOriginalRoot_mul_normalized p)
    simp only [Units.val_mul, map_mul, normalizedRootUnit_val, sourceSProductUnit_val, map_sub,
      map_one, hs, hu] at h
    have hei : w.val.2 ≠ 0 := by
      intro h
      have hw := w.property.2.2
      rw [h, zero_pow (by decide : 4 ≠ 0)] at hw
      exact (mul_ne_zero (pow_ne_zero _ w.property.1) (pow_ne_zero _ (sub_ne_zero.mpr w.property.2.1))) hw.symm
    have hden : w.val.1 * (w.val.1 - 1) / w.val.2 ≠ 0 :=
      div_ne_zero (mul_ne_zero w.property.1 (sub_ne_zero.mpr w.property.2.1)) hei
    apply mul_right_cancel₀ hden
    rw [h]
    field_simp [hei]
  refine Prod.ext ?_ (Prod.ext (Subtype.ext (Prod.ext hx hy)) (Subtype.ext (Prod.ext hs hz)))
  funext i
  change unbranchedCoverAffineHomeomorph .gaussian p (χ.comp (orderedCurveAffineInclusion p i)) = c i
  rw [hc]
  exact (unbranchedCoverAffineHomeomorph .gaussian p).apply_symm_apply (c i)

/-- Every ordered tuple in the stated charts is the tuple of a character
of the native affine Gaussian product. -/
theorem orderedPointOfCharacter_surjective : Function.Surjective (orderedPointOfCharacter p) :=
  (characterOfOrderedPoint_rightInverse p).surjective

private theorem auxiliaryCharacter_ext {b : AuxiliaryCurve}
    {f g : affineComplexPoints (AuxiliaryOpenRing b)}
    (hT : f (openCoordinateMap b (finiteParameterCoordinate b)) =
      g (openCoordinateMap b (finiteParameterCoordinate b)))
    (hR : f (openCoordinateMap b (finiteRootCoordinate b)) =
      g (openCoordinateMap b (finiteRootCoordinate b))) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (auxiliaryOpenDenominator b))
  apply AdjoinRoot.ringHom_ext
  · let f' := f.comp ((Algebra.algHom ℂ (AffineRing b) (AuxiliaryOpenRing b)).comp
      (AdjoinRoot.ofAlgHom ℂ (affinePolynomial b)))
    let g' := g.comp ((Algebra.algHom ℂ (AffineRing b) (AuxiliaryOpenRing b)).comp
      (AdjoinRoot.ofAlgHom ℂ (affinePolynomial b)))
    change f'.toRingHom = g'.toRingHom
    apply congrArg AlgHom.toRingHom
    apply Polynomial.algHom_ext
    exact hT
  · exact hR

private theorem tensorCharacter_ext {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {f g : affineComplexPoints (R ⊗[ℂ] S)}
    (hR : ∀ r : R, f (r ⊗ₜ[ℂ] (1 : S)) = g (r ⊗ₜ[ℂ] (1 : S)))
    (hS : ∀ s : S, f ((1 : R) ⊗ₜ[ℂ] s) = g ((1 : R) ⊗ₜ[ℂ] s)) : f = g := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r s =>
    have he : (r ⊗ₜ[ℂ] (1 : S)) * ((1 : R) ⊗ₜ[ℂ] s) = r ⊗ₜ[ℂ] s := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← he, map_mul, map_mul, hR, hS]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem orderedCharacter_ext {f g : affineComplexPoints (T p)}
    (hC : ∀ i, f.comp (orderedCurveAffineInclusion p i) = g.comp (orderedCurveAffineInclusion p i))
    (h₀ : f.comp (ellipticAffineInclusion p) = g.comp (ellipticAffineInclusion p))
    (hg : f.comp (gaussianAffineInclusion p) = g.comp (gaussianAffineInclusion p)) :
    f = g := by
  let C := OrderedCurveRing p
  let E := AuxiliaryOpenRing .E₀ ⊗[ℂ] AuxiliaryOpenRing .E_g
  let T₁ := C ⊗[ℂ] E
  let T₂ := C ⊗[ℂ] T₁
  let i₁ : T₂ →ₐ[ℂ] T p := Algebra.TensorProduct.includeRight
  let i₂ : T₁ →ₐ[ℂ] T p := i₁.comp Algebra.TensorProduct.includeRight
  let i₃ : E →ₐ[ℂ] T p := i₂.comp Algebra.TensorProduct.includeRight
  apply tensorCharacter_ext
  · intro r
    exact DFunLike.congr_fun (hC 0) r
  · intro y
    change (f.comp i₁) y = (g.comp i₁) y
    apply DFunLike.congr_fun
    apply tensorCharacter_ext
    · intro r
      exact DFunLike.congr_fun (hC 1) r
    · intro z
      change (f.comp i₂) z = (g.comp i₂) z
      apply DFunLike.congr_fun
      apply tensorCharacter_ext
      · intro r
        exact DFunLike.congr_fun (hC 2) r
      · intro w
        change (f.comp i₃) w = (g.comp i₃) w
        apply DFunLike.congr_fun
        apply tensorCharacter_ext
        · intro r
          exact DFunLike.congr_fun h₀ r
        · intro r
          exact DFunLike.congr_fun hg r

private theorem eval_originalRoot_mul_normalized (χ : affineComplexPoints (T p)) :
    χ (sourceOriginalRoot p : T p) * χ (normalizedRoot p) =
      χ (sourceS p) * (χ (sourceS p) - 1) := by
  simpa only [Units.val_mul, map_mul, normalizedRootUnit_val, sourceSProductUnit_val, map_sub, map_one]
    using congrArg (fun u : (T p)ˣ => χ ↑u) (sourceOriginalRoot_mul_normalized p)

theorem orderedPointOfCharacter_injective : Function.Injective (orderedPointOfCharacter p) := by
  intro f g h
  apply orderedCharacter_ext p
  · intro i
    apply (unbranchedCoverAffineHomeomorph .gaussian p).injective
    exact congrArg (fun a : OrderedOpen p => a.1 i) h
  · apply auxiliaryCharacter_ext
    · exact congrArg (fun a : OrderedOpen p => a.2.1.val.1) h
    · exact congrArg (fun a : OrderedOpen p => a.2.1.val.2) h
  · have hs : f (sourceS p) = g (sourceS p) := congrArg (fun a : OrderedOpen p => a.2.2.val.1) h
    have hz : f (sourceOriginalRoot p : T p) = g (sourceOriginalRoot p : T p) :=
      congrArg (fun a : OrderedOpen p => a.2.2.val.2) h
    apply auxiliaryCharacter_ext hs
    change f (normalizedRoot p) = g (normalizedRoot p)
    apply mul_left_cancel₀ ((sourceOriginalRoot p).isUnit.map f).ne_zero
    rw [eval_originalRoot_mul_normalized, hs, hz, eval_originalRoot_mul_normalized]

def orderedCharacterEquiv : affineComplexPoints (T p) ≃ OrderedOpen p :=
  Equiv.ofBijective (orderedPointOfCharacter p)
    ⟨orderedPointOfCharacter_injective p, orderedPointOfCharacter_surjective p⟩

/-- The actual analytic topology on the ordered affine product agrees with
the product topology of the five branch-free curves. -/
def orderedCharacterHomeomorph : affineComplexPoints (T p) ≃ₜ OrderedOpen p where
  toEquiv := orderedCharacterEquiv p
  continuous_toFun := by
    change Continuous (orderedPointOfCharacter p)
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      exact (unbranchedCoverAffineHomeomorph .gaussian p).continuous.comp
        (affineComplexPoints.comap (orderedCurveAffineInclusion p i)).continuous
    · apply Continuous.prodMk
      · exact ((affineComplexPoints.continuous_eval (sourceEllipticX p)).prodMk
          (affineComplexPoints.continuous_eval (sourceEllipticY p))).subtype_mk _
      · exact ((affineComplexPoints.continuous_eval (sourceS p)).prodMk
          (affineComplexPoints.continuous_eval (↑(sourceOriginalRoot p) : T p))).subtype_mk _
  continuous_invFun := (characterOfOrderedPoint_continuous p).congr fun a => by
    apply (orderedCharacterEquiv p).injective
    exact (characterOfOrderedPoint_rightInverse p a).trans
      ((orderedCharacterEquiv p).apply_symm_apply a).symm

/-- The fibres of the actual scheme morphism over the image of an ordered
cubic with distinct roots have exactly the asserted number of complex points. -/
theorem card_gaussianWeierstrassOpenMap_complexFibre
    (a : schemeComplexPoints (affineSchemeOver ℂ (T p)))
    (ha : Function.Injective (orderedParameter
      (orderedPointOfCharacter p ((affineSchemePointEquiv _).symm a)))) :
    Nat.card {q // schemeComplexPoints.map (gaussianWeierstrassOpenMap p) q =
      schemeComplexPoints.map (gaussianWeierstrassOpenMap p) a} = 1536 := by
  let e := (affineSchemePointEquiv (T p)).symm.trans (orderedCharacterEquiv p)
  have h (q : schemeComplexPoints (affineSchemeOver ℂ (T p))) :
      schemeComplexPoints.map (gaussianWeierstrassOpenMap p) q =
          schemeComplexPoints.map (gaussianWeierstrassOpenMap p) a ↔
        toWeierstrassPoint (e q) = toWeierstrassPoint (e a) :=
    (gaussianWeierstrassOpenMap_complexPoint_eq_iff p q a).trans (toWeierstrassPoint_eq_iff _ _).symm
  let E : {q // schemeComplexPoints.map (gaussianWeierstrassOpenMap p) q =
        schemeComplexPoints.map (gaussianWeierstrassOpenMap p) a} ≃
      {z // toWeierstrassPoint z = toWeierstrassPoint (e a)} := Equiv.subtypeEquiv e h
  rw [Nat.card_congr E]
  exact card_weierstrassFibre_of_distinct (e a) ha

#print axioms orderedPointOfCharacter_surjective
#print axioms card_gaussianWeierstrassOpenMap_complexFibre

end

end MumfordUpstream.GaussianWeierstrassScheme
