import MumfordUpstream.GaussianEllipticBettiRotation
import MumfordUpstream.QuadraticCompanionDivisor
import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField

/-! The actual Gaussian auxiliary elliptic curve has the chosen quadratic
weight-one Hodge structure. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Polynomial Module AlgebraicGeometry CategoryTheory Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BilinearRational.CM.Construction
open WeightOne.CM EmbeddingDecomposition.CM
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev K := PrimitiveDeckField .gaussian
private abbrev C := compactAuxiliaryVariety .E₀
private abbrev U := C.rationalCohomology 1

private def ρ (T : End ℚ U) (hT : T*T = -1) : K →ₐ[ℚ] End ℚ U :=
  Ideal.Quotient.liftₐ _ (aeval T) (by
    intro q hq
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hq
    change aeval T ((X^2+1 : ℚ[X]) * r) = 0
    simp only [map_mul,map_add,aeval_X,map_one,pow_two,hT,neg_add_cancel,zero_mul])

private theorem ρ_root (T : End ℚ U) (hT : T*T = -1) :
    ρ T hT (primitiveDeckRoot .gaussian) = T := by
  change ρ T hT (AdjoinRoot.root (X^2+1 : ℚ[X])) = T
  rw [← AdjoinRoot.mk_X]
  exact Polynomial.aeval_X T

private theorem holomorphic_finrank_two {W : Type*} [AddCommGroup W] [Module ℚ W]
    (H : WeightOneHodgeStructure W) (hW : finrank ℚ W = 2)
    (z : Complexification W) (hz : z ≠ 0) (hzH : z ∈ H.holomorphic) :
    finrank ℂ H.holomorphic = 1 := by
  let : FiniteDimensional ℚ W := H.finiteDimensional
  have hℂ : finrank ℂ (Complexification W) = 2 := by
    rw [Module.finrank_baseChange]
    exact hW
  have hp : 0 < finrank ℂ H.holomorphic := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨z,hzH⟩,fun h => hz (congrArg Subtype.val h)⟩
  let w := coefficientConjugation W z
  have hw : w ∈ H.antiholomorphic := (H.conjugate_mem z).mpr hzH
  have hw₀ : w ≠ 0 := fun he => hz (by simpa [w] using congrArg (coefficientConjugation W) he)
  have hn : 0 < finrank ℂ H.antiholomorphic := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨w,hw⟩,fun h => hw₀ (congrArg Subtype.val h)⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq H.holomorphic H.antiholomorphic
  rw [H.complementary.sup_eq_top,H.complementary.disjoint.eq_bot,finrank_top,finrank_bot,hℂ] at h
  omega

private theorem eigenspace_negI_finrank (T : End ℚ U) (u : Complexification U)
    (hu₀ : u ≠ 0) (hu : T.baseChange ℂ u = -Complex.I • u) :
    finrank ℂ (Module.End.eigenspace (T.baseChange ℂ) (-Complex.I)) = 1 := by
  let : FiniteDimensional ℚ U := rationalCohomology_finiteDimensional C 1
  have hDim : finrank ℂ (Complexification U) = 2 := by
    rw [Module.finrank_baseChange]
    exact compactEllipticRationalBetti_finrank
  let P := Module.End.eigenspace (T.baseChange ℂ) (-Complex.I)
  let Q := Module.End.eigenspace (T.baseChange ℂ) Complex.I
  have hp : 0 < finrank ℂ P := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨u,Module.End.mem_eigenspace_iff.mpr hu⟩,fun h => hu₀ (congrArg Subtype.val h)⟩
  let w := coefficientConjugation U u
  have hw : w ∈ Q := by
    rw [Module.End.mem_eigenspace_iff,baseChange_coefficientConjugation,hu,coefficientConjugation_complex_smul]
    simp [w]
  have hw₀ : w ≠ 0 := fun h => hu₀ (by simpa [w] using congrArg (coefficientConjugation U) h)
  have hn : 0 < finrank ℂ Q := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨w,hw⟩,fun h => hw₀ (congrArg Subtype.val h)⟩
  have hDisj : Disjoint P Q := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    have h := (Module.End.mem_eigenspace_iff.mp hx).symm.trans (Module.End.mem_eigenspace_iff.mp hy)
    have hnI : (-Complex.I : ℂ) - Complex.I ≠ 0 := by
      intro h
      have h' := congrArg Complex.im h
      norm_num at h'
    have h0 : ((-Complex.I : ℂ)-Complex.I) • x = 0 := by rw [sub_smul,h,sub_self]
    exact (smul_eq_zero.mp h0).resolve_left hnI
  have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hDisj.eq_bot,finrank_bot,add_zero] at h
  have hs : finrank ℂ (P ⊔ Q : Submodule ℂ (Complexification U)) ≤ 2 :=
    (P ⊔ Q).finrank_le.trans_eq hDim
  change finrank ℂ P = 1
  change finrank ℂ (P ⊔ Q : Submodule ℂ (Complexification U)) =
    finrank ℂ P + finrank ℂ Q at h
  omega

variable [NumberField K] [NumberField.IsCMField K]

/-- The rational cohomology of the native Gaussian elliptic factor
matches the quadratic CM type at the embedding carrying its
holomorphic rotation eigenvalue. -/
theorem exists_gaussianEllipticCompanionHodgeEquiv_with_rotation
    (σ : K →ₐ[ℚ] ℂ) (hσ : σ (primitiveDeckRoot .gaussian) = -Complex.I)
    (H : WeightOneHodgeStructure U) (hH : IsCanonicalH1 C H) :
    ∃ (t : compactCurve .E₀ ≅ compactCurve .E₀)
      (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀) (e : K ≃ₗ[ℚ] U),
      let T := (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 (Over.homMk t.hom ht : C.toOver ⟶ C.toOver)).hom
      compactAuxiliaryGenericPoint .E₀ ≫ t.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryWeierstrassDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E₀ ∧
      (ellipticChartInclusion false).left ≫ t.hom =
        Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫ (ellipticChartInclusion false).left ∧
      T.comp e.toLinearMap = e.toLinearMap.comp (scalarEndomorphism K (primitiveDeckRoot .gaussian)) ∧
      ∀ x, e.toLinearMap.baseChange ℂ x ∈ H.holomorphic ↔
        x ∈ (Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ).hodgeStructure.holomorphic := by
  obtain ⟨t,ht,hξ,hj,hT,u,hu₀,hu,huH⟩ := exists_compactEllipticRationalRotation_with_chart
  let T := (schemeBettiMap (ModuleCat.of ℚ ℚ) 1 (Over.homMk t.hom ht : C.toOver ⟶ C.toOver)).hom
  let R := ρ T hT
  let : FiniteDimensional ℚ U := H.finiteDimensional
  obtain ⟨u₀,hu₀'⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by
    rw [compactEllipticRationalBetti_finrank]; decide : 0 < finrank ℚ U)
  let f : K →ₗ[ℚ] U :=
    { toFun := fun a => R a u₀
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun a x => by rw [map_smul]; rfl }
  have hf : Function.Injective f := by
    apply (LinearMap.ker_eq_bot (f := f)).mp
    apply bot_unique
    intro a ha
    suffices he : a = 0 by rw [he]; exact Submodule.zero_mem _
    by_contra hn
    have he : R a u₀ = 0 := ha
    have h := congrArg (R a⁻¹) he
    change (R a⁻¹ * R a) u₀ = _ at h
    rw [← map_mul,inv_mul_cancel₀ hn,map_one,End.one_apply,map_zero] at h
    exact hu₀' h
  let e := LinearEquiv.ofBijective f ⟨hf,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((primitiveDeckField_finrank .gaussian).trans compactEllipticRationalBetti_finrank.symm)).mp hf⟩
  let η := Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ
  let v := embeddingVector K σ
  have hvH : v ∈ η.hodgeStructure.holomorphic :=
    Mumford.QuadraticCompanion.chosenType_holomorphic (primitiveDeckField_finrank .gaussian) σ
  have hv₀ : v ≠ 0 := embeddingVector_ne_zero K σ
  have hvDim : finrank ℂ η.hodgeStructure.holomorphic = 1 :=
    holomorphic_finrank_two η.hodgeStructure (primitiveDeckField_finrank .gaussian) v hv₀ hvH
  have hvSpan : η.hodgeStructure.holomorphic = ℂ ∙ v := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvH)
    rw [finrank_span_singleton hv₀,hvDim]
  have huH' : u ∈ H.holomorphic := by
    rw [hH.1]
    exact huH
  have huDim : finrank ℂ H.holomorphic = 1 :=
    holomorphic_finrank_two H compactEllipticRationalBetti_finrank u hu₀ huH'
  have hUspan : H.holomorphic = Module.End.eigenspace (T.baseChange ℂ) (-Complex.I) := by
    have hLine : H.holomorphic = ℂ ∙ u := by
      symm
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr huH')
      rw [finrank_span_singleton hu₀,huDim]
    rw [hLine]
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Module.End.mem_eigenspace_iff.mpr hu))
    rw [finrank_span_singleton hu₀,eigenspace_negI_finrank T u hu₀ hu]
  have hComm : T.comp f = f.comp (scalarEndomorphism K (primitiveDeckRoot .gaussian)) := by
    apply LinearMap.ext
    intro a
    change T (R a u₀) = R (primitiveDeckRoot .gaussian * a) u₀
    rw [map_mul,End.mul_apply,ρ_root]
  have hV : f.baseChange ℂ v ∈ H.holomorphic := by
    rw [hUspan,Module.End.mem_eigenspace_iff]
    have h := congrArg (LinearMap.baseChange ℂ) hComm
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at h
    have h' := DFunLike.congr_fun h v
    change T.baseChange ℂ (f.baseChange ℂ v) =
      f.baseChange ℂ ((scalarEndomorphism K (primitiveDeckRoot .gaussian)).baseChange ℂ v) at h'
    rw [show (scalarEndomorphism K (primitiveDeckRoot .gaussian)).baseChange ℂ v =
      σ (primitiveDeckRoot .gaussian) • v from embeddingVector_eigen K _ σ,map_smul,hσ] at h'
    exact h'
  let eℂ := e.baseChange ℚ ℂ _ _
  have hvImage : H.holomorphic = ℂ ∙ eℂ v := by
    change eℂ v ∈ H.holomorphic at hV
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hV)
    have hne : eℂ v ≠ 0 := fun h => hv₀ (eℂ.injective (h.trans (map_zero eℂ).symm))
    rw [finrank_span_singleton hne,huDim]
  refine ⟨t,ht,e,hξ,hj,hComm,fun x => ?_⟩
  change eℂ x ∈ H.holomorphic ↔ x ∈ η.hodgeStructure.holomorphic
  rw [hvImage,hvSpan]
  constructor
  · intro hx
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.mem_span_singleton.mpr ⟨s,eℂ.injective ((map_smul eℂ _ _).trans hs)⟩
  · intro hx
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hx
    exact Submodule.mem_span_singleton.mpr ⟨s,(map_smul eℂ _ _).symm.trans (congrArg eℂ hs)⟩

theorem exists_gaussianEllipticCompanionHodgeEquiv
    (σ : K →ₐ[ℚ] ℂ) (hσ : σ (primitiveDeckRoot .gaussian) = -Complex.I)
    (H : WeightOneHodgeStructure U) (hH : IsCanonicalH1 C H) :
    ∃ e : K ≃ₗ[ℚ] U, ∀ x, e.toLinearMap.baseChange ℂ x ∈ H.holomorphic ↔
      x ∈ (Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ).hodgeStructure.holomorphic := by
  obtain ⟨t,ht,e,_,_,_,he⟩ := exists_gaussianEllipticCompanionHodgeEquiv_with_rotation σ hσ H hH
  exact ⟨e,he⟩

#print axioms exists_gaussianEllipticCompanionHodgeEquiv_with_rotation
#print axioms exists_gaussianEllipticCompanionHodgeEquiv

end

end MumfordUpstream.GaussianAuxiliaryCurves
