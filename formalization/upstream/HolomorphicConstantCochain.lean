import MumfordUpstream.HolomorphicConstantAugmentation
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafQuasiIso

/-! The native holomorphic de Rham complex resolves the standard
complex constants through the literal holomorphic scalar inclusion. -/

namespace MumfordUpstream.NativeHolomorphicSheafPullback

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

private abbrev C := ModuleCat.{0} ℂ
private abbrev T := TopCat.of M
private abbrev S := (T M).Sheaf C
private abbrev K := SheafComplex.sheafComplex E M
private abbrev I := SheafComplex.inclusionSheafMap E M
private abbrev Z := DeRhamResolution.constantComplexSheafOn (T M)
private abbrev a := holomorphicConstantToZeroSheaf E M

private theorem holomorphicInclusionSheafTerm_app_injective (n : ℕ) (V : (Opens (T M))ᵒᵖ) :
    Function.Injective (((I E M).f n).hom.app V) := by
  intro x y h
  let u := SheafSections.holomorphicSheafSectionIso E M V.unop n
  let a₀ := u.inv x
  let b₀ := u.inv y
  have hx : u.hom a₀ = x := ConcreteCategory.congr_hom u.inv_hom_id x
  have hy : u.hom b₀ = y := ConcreteCategory.congr_hom u.inv_hom_id y
  rw [← hx,← hy] at h
  change ((I E M).f n).hom.app V (u.hom a₀) = ((I E M).f n).hom.app V (u.hom b₀) at h
  have h₀ := SheafSections.holomorphicSheafSectionIso_inclusion E M V.unop n a₀
  have h₁ := SheafSections.holomorphicSheafSectionIso_inclusion E M V.unop n b₀
  let e := IntrinsicOpenEquivalence.intrinsicOpenFormEquiv E V.unop n
  have h' : e.symm (DeRhamComplex.inclusion E V.unop n a₀) =
      e.symm (DeRhamComplex.inclusion E V.unop n b₀) := h₀.symm.trans (h.trans h₁)
  exact hx.symm.trans ((congrArg u.hom ((HolomorphicPullback.inclusion_injective n)
    (e.symm.injective h'))).trans hy)

theorem holomorphicInclusionSheafTerm_mono (n : ℕ) : Mono ((I E M).f n) := by
  constructor
  intro K₀ f g h
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  apply holomorphicInclusionSheafTerm_app_injective E M n V
  exact ConcreteCategory.congr_hom (congrArg (fun m => m.hom.app V) h) x

private theorem holomorphicConstantToZeroSheaf_d :
    a E M ≫ (K E M).d 0 1 = 0 := by
  letI : Mono ((I E M).f 1) := holomorphicInclusionSheafTerm_mono E M 1
  apply (cancel_mono ((I E M).f 1)).mp
  have h : (K E M).d 0 1 ≫ (I E M).f 1 =
      (I E M).f 0 ≫ (SheafDeRham.manifoldDeRhamSheafComplex E M).d 0 1 := ((I E M).comm 0 1).symm
  rw [Category.assoc,h,← Category.assoc,holomorphicConstantToZeroSheaf_inclusion,
    DeRhamResolution.manifoldConstantToDeRham_comp_d,zero_comp]

def holomorphicConstantAugmentation :
    (CochainComplex.single₀ (S M)).obj (Z M) ⟶ K E M :=
  (CochainComplex.fromSingle₀Equiv (K E M) (Z M)).symm
    ⟨a E M,holomorphicConstantToZeroSheaf_d E M⟩

theorem holomorphicConstantAugmentation_inclusion :
    holomorphicConstantAugmentation E M ≫ I E M = DeRhamResolution.manifoldDeRhamSheafAugmentation E M := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    change (holomorphicConstantAugmentation E M).f 0 ≫ (I E M).f 0 = _
    rw [holomorphicConstantAugmentation,CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    change (singleObjXSelf (.up ℕ) 0 (Z M)).hom ≫ a E M ≫ (I E M).f 0 = _
    rw [holomorphicConstantToZeroSheaf_inclusion]
    rfl
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 (Z M) (n+1) (Nat.succ_ne_zero n)).eq_of_src _ _

variable [FiniteDimensional ℝ E]

theorem holomorphicConstantAugmentation_quasiIso : QuasiIso (holomorphicConstantAugmentation E M) := by
  letI : QuasiIso (I E M) := SheafQuasiIso.inclusionSheafMap_quasiIso E M
  letI : QuasiIso (holomorphicConstantAugmentation E M ≫ I E M) :=
    (holomorphicConstantAugmentation_inclusion E M).symm ▸
      DeRhamResolution.manifoldDeRhamSheafAugmentation_quasiIso E M
  exact quasiIso_of_comp_right (holomorphicConstantAugmentation E M) (I E M)

#print axioms holomorphicConstantAugmentation_quasiIso

end
end MumfordUpstream.NativeHolomorphicSheafPullback
