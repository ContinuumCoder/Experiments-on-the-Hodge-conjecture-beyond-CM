import MumfordUpstream.RationalCurveFromParameterOpen
import MumfordUpstream.GaussianPrincipalParameterPoints
import MumfordUpstream.ComplexPointDominantOpen
import MumfordUpstream.MarkedRationalCurveCommonOpen

/-! Straight-line interpolation on a principal affine open produces
marked rational curves after extension to a proper target. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassGraphComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev P := compactPeriodParameterLine

/-- The two prescribed points are retained when the interpolation line is
restricted to the inverse image of the principal open. -/
theorem exists_affineCurve_of_affineOpenCharacters {ι : Type}
    (m : MvPolynomial ι ℂ) {Y : Over (Spec (.of ℂ))}
    (k : affineSchemeOver ℂ (Localization.Away m) ⟶ Y)
    (χ₀ χ₁ : Localization.Away m →ₐ[ℂ] ℂ) :
    ∃ (U : Over (Spec (.of ℂ))) (q : U ⟶ P) (_ : IsOpenImmersion q.left) (g : U ⟶ Y)
      (x y : schemeComplexPoints U), x ≫ q = finiteParameterPoint 0 ∧ y ≫ q = finiteParameterPoint 1 ∧
      x ≫ g = affineSchemePointEquiv _ χ₀ ≫ k ∧ y ≫ g = affineSchemePointEquiv _ χ₁ ≫ k := by
  let B := MvPolynomial ι ℂ
  let S := Localization.Away m
  let C := Polynomial.C (R := ℂ)
  let v (χ : S →ₐ[ℂ] ℂ) (j : ι) := χ (algebraMap B S (MvPolynomial.X j))
  let d : B →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun j => C (v χ₀ j) + (C (v χ₁ j) - C (v χ₀ j)) * Polynomial.X)
  let g := d m
  let T := Localization.Away g
  let e₀ : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval 0
  let e₁ : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval 1
  have he₀ : e₀.comp d = χ₀.comp (Algebra.algHom ℂ B S) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply,d,aeval_X,e₀,map_add,map_mul,
      Polynomial.aeval_C,Polynomial.aeval_X,mul_zero,add_zero]
    exact Polynomial.aeval_C _ _
  have he₁ : e₁.comp d = χ₁.comp (Algebra.algHom ℂ B S) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply,d,aeval_X,e₁,map_add,map_mul,
      map_sub,Polynomial.aeval_C,Polynomial.aeval_X,mul_one,add_sub_cancel]
    exact Polynomial.aeval_C _ _
  have hg₀ : IsUnit (e₀ g) := by
    change IsUnit ((e₀.comp d) m)
    rw [he₀]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) m).map χ₀
  have hg₁ : IsUnit (e₁ g) := by
    change IsUnit ((e₁.comp d) m)
    rw [he₁]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) m).map χ₁
  let E₀ : T →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom g hg₀
  let E₁ : T →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom g hg₁
  let j : Polynomial ℂ →ₐ[ℂ] T := Algebra.algHom ℂ _ T
  let D : S →ₐ[ℂ] T := IsLocalization.Away.liftAlgHom m
    (show IsUnit ((j.comp d) m) from IsLocalization.Away.algebraMap_isUnit g)
  have hE₀ : E₀.comp j = e₀ := by
    apply AlgHom.ext
    intro a
    change (IsLocalization.Away.liftAlgHom g hg₀) (algebraMap (Polynomial ℂ) T a) = e₀ a
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  have hE₁ : E₁.comp j = e₁ := by
    apply AlgHom.ext
    intro a
    change (IsLocalization.Away.liftAlgHom g hg₁) (algebraMap (Polynomial ℂ) T a) = e₁ a
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  have hD : D.comp (Algebra.algHom ℂ B S) = j.comp d := by
    apply AlgHom.ext
    intro a
    change (IsLocalization.Away.liftAlgHom m
      (show IsUnit ((j.comp d) m) from IsLocalization.Away.algebraMap_isUnit g)) (algebraMap B S a) = (j.comp d) a
    rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
    rfl
  have h₀ : E₀.comp D = χ₀ := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers m)
    have h : (E₀.comp D).comp (Algebra.algHom ℂ B S) = χ₀.comp (Algebra.algHom ℂ B S) := by
      rw [AlgHom.comp_assoc,hD,← AlgHom.comp_assoc,hE₀,he₀]
    exact congrArg AlgHom.toRingHom h
  have h₁ : E₁.comp D = χ₁ := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers m)
    have h : (E₁.comp D).comp (Algebra.algHom ℂ B S) = χ₁.comp (Algebra.algHom ℂ B S) := by
      rw [AlgHom.comp_assoc,hD,← AlgHom.comp_assoc,hE₁,he₁]
    exact congrArg AlgHom.toRingHom h
  let q := gaussianPrincipalParameterOpenOver g
  let H := affineAlgHomOverSpecEquiv ℂ S T D
  let a₀ := affineSchemePointEquiv T E₀
  let a₁ := affineSchemePointEquiv T E₁
  have hq₀ : a₀ ≫ q = finiteParameterPoint 0 := by
    change affineSchemePointEquiv T E₀ ≫ (_ ≫ finiteParameterChartOver) = _
    rw [← Category.assoc,← affineSchemePointEquiv_comap]
    change affineSchemePointEquiv (Polynomial ℂ) (E₀.comp j) ≫ finiteParameterChartOver = _
    rw [hE₀]
    rfl
  have hq₁ : a₁ ≫ q = finiteParameterPoint 1 := by
    change affineSchemePointEquiv T E₁ ≫ (_ ≫ finiteParameterChartOver) = _
    rw [← Category.assoc,← affineSchemePointEquiv_comap]
    change affineSchemePointEquiv (Polynomial ℂ) (E₁.comp j) ≫ finiteParameterChartOver = _
    rw [hE₁]
    rfl
  refine ⟨_,q,inferInstance,H ≫ k,a₀,a₁,hq₀,hq₁,?_,?_⟩
  · change affineSchemePointEquiv T E₀ ≫ (_ ≫ k) = _
    rw [← Category.assoc,← affineSchemePointEquiv_comap]
    change affineSchemePointEquiv S (E₀.comp D) ≫ k = _
    rw [h₀]
  · change affineSchemePointEquiv T E₁ ≫ (_ ≫ k) = _
    rw [← Category.assoc,← affineSchemePointEquiv_comap]
    change affineSchemePointEquiv S (E₁.comp D) ≫ k = _
    rw [h₁]

theorem exists_rationalCurve_of_affineOpenCharacters {ι : Type}
    (m : MvPolynomial ι ℂ) {Y : Over (Spec (.of ℂ))} [IsProper Y.hom]
    (k : affineSchemeOver ℂ (Localization.Away m) ⟶ Y)
    (χ₀ χ₁ : Localization.Away m →ₐ[ℂ] ℂ) :
    ∃ g : P ⟶ Y, finiteParameterPoint 0 ≫ g = affineSchemePointEquiv _ χ₀ ≫ k ∧
      reciprocalParameterPoint 0 ≫ g = affineSchemePointEquiv _ χ₁ ≫ k := by
  obtain ⟨U,q,hq,g,x,y,hx,hy,hxg,hyg⟩ := exists_affineCurve_of_affineOpenCharacters m k χ₀ χ₁
  let : IsOpenImmersion q.left := hq
  obtain ⟨l,hl₀,hl₁⟩ := exists_markedRationalCurve_of_parameterOpen q g x y 0 1 hx hy
  exact ⟨l,hl₀.trans hxg,hl₁.trans hyg⟩

/-- A prescribed nonempty open in the image already suffices for the
target's rational connectedness. -/
theorem rationallyConnected_of_affineOpen_pointCover {ι : Type}
    (m : MvPolynomial ι ℂ) (Y : Variety)
    (f : affineSchemeOver ℂ (Localization.Away m) ⟶ Y.toOver)
    (U : Y.carrier.Opens) (hU : U ≠ ⊥)
    (h : ∀ y : schemeComplexPoints Y.toOver, y.underlying ∈ U →
      ∃ χ : Localization.Away m →ₐ[ℂ] ℂ, affineSchemePointEquiv _ χ ≫ f = y) :
    RationallyConnected Y := by
  let : IsProper Y.toOver.hom := Y.presentation.isProper
  refine ⟨U,hU,?_⟩
  intro x y hx hy
  obtain ⟨a,ha⟩ := h x hx
  obtain ⟨b,hb⟩ := h y hy
  obtain ⟨g,hg₀,hg₁⟩ := exists_rationalCurve_of_affineOpenCharacters m f a b
  exact ⟨g,hg₀.trans ha,hg₁.trans hb⟩

#print axioms rationallyConnected_of_affineOpen_pointCover

/-- The parametrization supplies rational curves on any proper model
that shares a nonempty open with the covered integral scheme. -/
theorem rationallyConnected_of_affineOpen_commonOpen {ι : Type}
    (m : MvPolynomial ι ℂ) (Y : Variety) {Z : Over (Spec (.of ℂ))} [IrreducibleSpace Z.left]
    (f : affineSchemeOver ℂ (Localization.Away m) ⟶ Z)
    (O : Z.left.Opens) (hO : O ≠ ⊥)
    (h : ∀ y : schemeComplexPoints Z, y.underlying ∈ O →
      ∃ χ : Localization.Away m →ₐ[ℂ] ℂ, affineSchemePointEquiv _ χ ≫ f = y)
    (hCommon : CommonNonemptyOpen Y.toOver Z) : RationallyConnected Y := by
  let : IsProper Y.toOver.hom := Y.presentation.isProper
  obtain ⟨U,hU,i,j,hi,hj⟩ := hCommon
  let : IsOpenImmersion i.left := hi
  let : IsOpenImmersion j.left := hj
  let D := j.left ⁻¹ᵁ O
  let V : Y.toOver.left.Opens := ⟨i.left '' (D : Set U.left),i.left.isOpenEmbedding.isOpenMap _ D.isOpen⟩
  have hV : V ≠ ⊥ := by
    have hI : IsPreirreducible (Set.univ : Set Z.left) := PreirreducibleSpace.isPreirreducible_univ
    obtain ⟨x,_,hx,hxO⟩ := hI (Set.range j.left) O j.left.isOpenEmbedding.isOpen_range O.isOpen
      (by obtain ⟨u⟩ := hU; exact ⟨j.left u,Set.mem_univ _,Set.mem_range_self u⟩)
      (by obtain ⟨v,hv⟩ := (O.ne_bot_iff_nonempty.mp hO); exact ⟨v,Set.mem_univ _,hv⟩)
    obtain ⟨u,rfl⟩ := hx
    have hu : i.left u ∈ V := ⟨u,hxO,rfl⟩
    intro hBot
    rw [hBot] at hu
    exact hu
  have hLift (y : schemeComplexPoints Y.toOver) (hy : y.underlying ∈ V) :
      ∃ (u : schemeComplexPoints U) (χ : Localization.Away m →ₐ[ℂ] ℂ),
        u ≫ i = y ∧ affineSchemePointEquiv _ χ ≫ f = u ≫ j := by
    obtain ⟨z,hz,hzy⟩ : y.underlying ∈ i.left '' (D : Set U.left) := hy
    obtain ⟨u,hu⟩ : y ∈ Set.range (schemeComplexPoints.map i) := by
      rw [schemeComplexPoints.range_map_of_isOpenImmersion i]
      exact ⟨z,hzy⟩
    have he : u.underlying = z := i.left.isOpenEmbedding.injective
      ((congrArg schemeComplexPoints.underlying hu).trans hzy.symm)
    have hMem : schemeComplexPoints.underlying (u ≫ j) ∈ O := by
      change j.left u.underlying ∈ O
      rwa [he]
    obtain ⟨χ,hχ⟩ := h (u ≫ j) hMem
    exact ⟨u,χ,hu,hχ⟩
  refine ⟨V,hV,fun x y hx hy => ?_⟩
  obtain ⟨x',χ,hx',hχ⟩ := hLift x hx
  obtain ⟨y',ψ,hy',hψ⟩ := hLift y hy
  obtain ⟨T,e,he,g,u,v,hu,hv,hug,hvg⟩ := exists_affineCurve_of_affineOpenCharacters m f χ ψ
  let : IsOpenImmersion e.left := he
  obtain ⟨F,hF₀,hF₁⟩ := exists_markedRationalCurve_through_commonOpen e g j i u v x' y' 0 1 hu hv
    (hug.trans hχ) (hvg.trans hψ)
  exact ⟨F,hF₀.trans hx',hF₁.trans hy'⟩

#print axioms rationallyConnected_of_affineOpen_commonOpen

end
end Mumford.Betti
