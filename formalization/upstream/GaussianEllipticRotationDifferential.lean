import MumfordUpstream.GaussianEllipticAffineAtlas
import MumfordUpstream.GaussianAuxiliaryEllipticModels
import MumfordUpstream.GaussianEllipticGlobalForm

/-! The deck character of the meromorphic Weierstrass differential. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Polynomial MumfordUpstream.CyclicPeriodCompactCurve
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev F := CurveField .E₀
private abbrev x : F := parameter .E₀
private abbrev y : F := root .E₀
private abbrev i : F := algebraMap ℂ F Complex.I
private abbrev g := gaussianAuxiliaryWeierstrassDeck

private abbrev A := AffineRing .E₀
private abbrev a : A := ellipticAffineX
private abbrev b : A := ellipticAffineY
private abbrev iA : A := algebraMap ℂ A Complex.I

private theorem ellipticAffineRotation_relation :
    (affinePolynomial .E₀).eval₂ (Polynomial.aeval (-a)).toRingHom (-iA * b) = 0 := by
  let e : ℂ[X] →ₐ[ℂ] A := Polynomial.aeval (-a)
  change (X ^ 2 - C (radicand .E₀)).eval₂ e.toRingHom (-iA * b) = 0
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  change (-iA * b)^2 - (Polynomial.aeval (-a) : ℂ[X] →ₐ[ℂ] A) (X * (X^2 + 1)) = 0
  rw [map_mul,map_add,map_pow,Polynomial.aeval_X,map_one]
  have hI : iA^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  rw [mul_pow,neg_sq,hI]
  linear_combination -ellipticAffine_equation

/-- The prescribed rotation is regular on the original finite affine chart. -/
def ellipticAffineRotation : A →ₐ[ℂ] A :=
  AdjoinRoot.liftAlgHom (affinePolynomial .E₀) (Polynomial.aeval (-a)) (-iA * b)
    ellipticAffineRotation_relation

theorem ellipticAffineRotation_x : ellipticAffineRotation a = -a := by
  change ellipticAffineRotation (AdjoinRoot.of (affinePolynomial .E₀) X) = _
  exact (AdjoinRoot.liftAlgHom_of _ _ _ _ X).trans (Polynomial.aeval_X _)

theorem ellipticAffineRotation_y : ellipticAffineRotation b = -iA * b :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem affineRotation_sq_x :
    ellipticAffineRotation (ellipticAffineRotation a) = a := by
  rw [ellipticAffineRotation_x, map_neg, ellipticAffineRotation_x, neg_neg]

private theorem affineRotation_sq_y :
    ellipticAffineRotation (ellipticAffineRotation b) = -b := by
  have hi : ellipticAffineRotation (-iA) = -iA := by
    rw [map_neg, ellipticAffineRotation.commutes]
  have hI : iA ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [ellipticAffineRotation_y, map_mul, hi, ellipticAffineRotation_y, ← mul_assoc,
    ← pow_two, neg_sq, hI, neg_one_mul]

/-- The finite affine rotation has fourth power the identity on the
native coordinate algebra. -/
theorem ellipticAffineRotation_fourth :
    (ellipticAffineRotation.comp ellipticAffineRotation).comp
      (ellipticAffineRotation.comp ellipticAffineRotation) = AlgHom.id ℂ A := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    change ellipticAffineRotation (ellipticAffineRotation
      (ellipticAffineRotation (ellipticAffineRotation a))) = a
    rw [affineRotation_sq_x, affineRotation_sq_x]
  · change ellipticAffineRotation (ellipticAffineRotation
      (ellipticAffineRotation (ellipticAffineRotation b))) = b
    rw [affineRotation_sq_y, map_neg, map_neg, affineRotation_sq_y, neg_neg]

theorem ellipticAffineRotation_bijective : Function.Bijective ellipticAffineRotation := by
  let inverse (z : A) := ellipticAffineRotation
    (ellipticAffineRotation (ellipticAffineRotation z))
  have h (z : A) : ellipticAffineRotation (inverse z) = z :=
    DFunLike.congr_fun ellipticAffineRotation_fourth z
  exact ⟨(show Function.LeftInverse inverse ellipticAffineRotation from h).injective,
    (show Function.RightInverse inverse ellipticAffineRotation from h).surjective⟩

private abbrev gA : A →ₐ[ℂ] F := (affineEmbedding .E₀).restrictScalars ℂ

private theorem affineChartToField_y : gA b = y := by
  rw [show b = AdjoinRoot.mk (affinePolynomial .E₀) X from AdjoinRoot.mk_X.symm]
  change affineEmbedding .E₀ (AdjoinRoot.mk (affinePolynomial .E₀) X) = _
  rw [affineEmbedding_mk, map_X, AdjoinRoot.mk_X]

/-- The regular affine endomorphism is the restriction of the prescribed
automorphism of the Weierstrass function field. -/
theorem ellipticAffineRotation_toField :
    (ellipticChartToField false).comp ellipticAffineRotation =
      g.toAlgHom.comp (ellipticChartToField false) := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    change gA (ellipticAffineRotation a) = g (gA a)
    have ha : gA a = x := ellipticAffineX_toField
    rw [ellipticAffineRotation_x]
    exact (map_neg gA a).trans (by rw [ha,gaussianAuxiliaryWeierstrassDeck_parameter])
  · change gA (ellipticAffineRotation b) = g (gA b)
    have hiA : gA (-iA) = -i :=
      (map_neg gA iA).trans (congrArg (fun z : F => -z) (gA.commutes Complex.I))
    rw [ellipticAffineRotation_y]
    exact (map_mul gA (-iA) b).trans (by
      rw [hiA,affineChartToField_y,gaussianAuxiliaryWeierstrassDeck_root])

private abbrev j := (ellipticChartInclusion false).left
private abbrev ξ := compactAuxiliaryGenericPoint .E₀
private abbrev π := compactStructureMap .E₀
private abbrev r := Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom)
private abbrev η := Spec.map (CommRingCat.ofHom gA.toRingHom)
private abbrev s := Spec.map (CommRingCat.ofHom g.toRingHom)

private theorem affineGeneric_dominant : IsDominant η := by
  constructor
  change DenseRange (PrimeSpectrum.comap gA.toRingHom)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  intro x hx
  have hx0 : gA x = 0 := hx
  have hi : Function.Injective gA := affineEmbedding_injective .E₀
  have hz : x = 0 := hi (hx0.trans (map_zero gA).symm)
  simpa only [hz] using (nilradical A).zero_mem

private theorem affineRotation_over :
    r ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun f : ℂ →+* A => Spec.map (CommRingCat.ofHom f))
    ellipticAffineRotation.comp_algebraMap

/-- The compact rotation agrees with the explicit affine rotation on
the original Weierstrass open. -/
theorem exists_compactEllipticRotation_restrict :
    ∃ t : compactCurve .E₀ ≅ compactCurve .E₀,
      t.hom ≫ π = π ∧ ξ ≫ t.hom = s ≫ ξ ∧ j ≫ t.hom = r ≫ j := by
  obtain ⟨t,ht,hη⟩ := exists_compactAuxiliary_iso_of_fieldEquiv .E₀ .E₀ g
  let : IsProper π := compactStructureMap_isProper .E₀
  let : IsDominant η := affineGeneric_dominant
  have hChart : η ≫ j = ξ := ellipticChartToField_generic false
  have hAffine : η ≫ r = s ≫ η := by
    rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun f : A →ₐ[ℂ] F => Spec.map (CommRingCat.ofHom f.toRingHom))
      ellipticAffineRotation_toField
  refine ⟨t,ht,hη,?_⟩
  apply ext_of_isDominant_of_isSeparated π _ η
  · rw [← Category.assoc,hChart,hη,← Category.assoc,hAffine,Category.assoc,hChart]
  · have hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
      (ellipticChartInclusion false).w
    rw [Category.assoc,ht,Category.assoc,hj,affineRotation_over]

/-- The rotation preserves the distinguished affine chart as an open
subscheme of the compact normalization. -/
theorem exists_compactEllipticRotation_preserves_finite_chart :
    ∃ t : compactCurve .E₀ ≅ compactCurve .E₀,
      t.hom ≫ π = π ∧ ξ ≫ t.hom = s ≫ ξ ∧ j ≫ t.hom = r ≫ j ∧
      t.hom ⁻¹ᵁ ellipticChartOpen false = ellipticChartOpen false := by
  obtain ⟨t,ht,hξ,hj⟩ := exists_compactEllipticRotation_restrict
  refine ⟨t,ht,hξ,hj,?_⟩
  let e := AlgEquiv.ofBijective ellipticAffineRotation ellipticAffineRotation_bijective
  have : IsIso (CommRingCat.ofHom ellipticAffineRotation.toRingHom) :=
    inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
  have hr : Function.Surjective r := r.homeomorph.surjective
  have htInj : Function.Injective t.hom := t.hom.homeomorph.injective
  rw [ellipticChartOpen_eq_opensRange]
  ext x
  change t.hom x ∈ Set.range j ↔ x ∈ Set.range j
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := hr y
    have hzT : t.hom (j z) = j (r z) := congrArg (fun f => f z) hj
    exact ⟨z,htInj (hzT.trans ((congrArg j hz).trans hy))⟩
  · rintro ⟨y,rfl⟩
    exact ⟨r y,(congrArg (fun f => f y) hj).symm⟩

/-- On sections of the finite open, the native compact pullback has
exactly the affine formula for the two Weierstrass coordinates. -/
theorem ellipticAffineRotation_on_sections
    (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (hj : j ≫ t.hom = r ≫ j)
    (hW : t.hom ⁻¹ᵁ ellipticChartOpen false = ellipticChartOpen false) :
    let U := ellipticChartOpen false
    (t.hom.appLE U U hW.ge).hom.comp (ellipticChartSectionsEquiv false).toRingHom =
      (ellipticChartSectionsEquiv false).toRingHom.comp ellipticAffineRotation.toRingHom := by
  dsimp only
  let U := ellipticChartOpen false
  let e := CommRingCat.ofHom (ellipticChartSectionsEquiv false).toRingHom
  let q := t.hom.appLE U U hW.ge
  let w := CommRingCat.ofHom ellipticAffineRotation.toRingHom
  have hS := ellipticChartSectionsEquiv_spec false
  have hApp : Spec.map q ≫ (ellipticChartOpen_isAffine false).fromSpec =
      (ellipticChartOpen_isAffine false).fromSpec ≫ t.hom :=
    (ellipticChartOpen_isAffine false).SpecMap_appLE_fromSpec t.hom
      (ellipticChartOpen_isAffine false) hW.ge
  have h : Spec.map (e ≫ q) ≫ j = Spec.map (w ≫ e) ≫ j := by
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hS,
      show Spec.map w ≫ j = j ≫ t.hom from hj.symm, ← Category.assoc, hS, hApp]
  have hinj : Spec.map (e ≫ q) = Spec.map (w ≫ e) := (cancel_mono j).mp h
  have he : e ≫ q = w ≫ e := Quiver.Hom.op_inj (Scheme.Spec.map_injective hinj)
  exact congrArg CommRingCat.Hom.hom he

/-- The meromorphic form glued in the two compact charts. -/
def ellipticWeierstrassMeromorphicForm : Ω[F⁄ℂ] :=
  ((2 : F) * y)⁻¹ • KaehlerDifferential.D ℂ F x

/-- Pullback by the original Weierstrass rotation multiplies the
meromorphic differential by the inverse Gaussian character. -/
theorem ellipticWeierstrassMeromorphicForm_deck :
    kaehlerChartPullback g.toAlgHom ellipticWeierstrassMeromorphicForm =
      (-i) • ellipticWeierstrassMeromorphicForm := by
  have hi : i * i = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hiInv : (-i)⁻¹ = i := by
    apply inv_eq_of_mul_eq_one_right
    rw [neg_mul, hi, neg_neg]
  unfold ellipticWeierstrassMeromorphicForm
  rw [kaehlerChartPullback_smul, kaehlerChartPullback_D]
  have hx : g.toAlgHom x = -x := gaussianAuxiliaryWeierstrassDeck_parameter
  have hy : g.toAlgHom y = -i * y := gaussianAuxiliaryWeierstrassDeck_root
  rw [map_inv₀, map_mul, map_ofNat, hy, hx, map_neg, smul_neg, ← neg_smul, smul_smul]
  congr 1
  rw [show (2 : F) * (-i * y) = (-i) * (2 * y) by ring, mul_inv_rev, hiInv, neg_mul, mul_comm]

private theorem affineDifferential_toField_injective :
    Function.Injective (kaehlerChartPullback gA) := by
  let e := ellipticAffineDifferentialBasis
  intro u v huv
  obtain ⟨c,rfl⟩ := e.surjective u
  obtain ⟨d,rfl⟩ := e.surjective v
  change kaehlerChartPullback gA (c • ellipticAffineDifferential) =
    kaehlerChartPullback gA (d • ellipticAffineDifferential) at huv
  rw [kaehlerChartPullback_smul,kaehlerChartPullback_smul] at huv
  have h : (gA c - gA d) • kaehlerChartPullback gA ellipticAffineDifferential = 0 := by
    rw [sub_smul,huv,sub_self]
  have hcd : c = d := (affineEmbedding_injective .E₀)
    (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right ellipticAffineDifferential_toField_ne_zero))
  rw [hcd]

/-- The deck character is already present in the original affine
differential sheaf, including its sections at the branch points. -/
theorem ellipticAffineDifferential_deck :
    kaehlerChartPullback ellipticAffineRotation ellipticAffineDifferential =
      (-iA) • ellipticAffineDifferential := by
  apply affineDifferential_toField_injective
  have h : gA.comp ellipticAffineRotation = g.toAlgHom.comp gA := ellipticAffineRotation_toField
  have hw : kaehlerChartPullback gA ellipticAffineDifferential =
      ellipticWeierstrassMeromorphicForm := ellipticAffineDifferential_toField
  have hI : gA (-iA) = -i :=
    (map_neg gA iA).trans (congrArg (fun z : F => -z) (gA.commutes Complex.I))
  rw [← kaehlerChartPullback_comp,h,kaehlerChartPullback_comp,hw,
    ellipticWeierstrassMeromorphicForm_deck,kaehlerChartPullback_smul,hI,hw]

#print axioms ellipticWeierstrassMeromorphicForm_deck
#print axioms ellipticAffineDifferential_deck
#print axioms ellipticAffineRotation_toField
#print axioms ellipticAffineRotation_bijective
#print axioms exists_compactEllipticRotation_restrict
#print axioms exists_compactEllipticRotation_preserves_finite_chart
#print axioms ellipticAffineRotation_on_sections

end

end MumfordUpstream.GaussianAuxiliaryCurves
