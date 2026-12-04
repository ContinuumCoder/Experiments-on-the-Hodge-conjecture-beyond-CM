import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.CoefficientSingularSheafResolution
import OAI.AlgebraicTopology.Cohomology.Singular.Contractible
import MumfordUpstream.RationalOpenCochainComparison

/-!
# Cohomology of a constant rational coefficient module

The upstream singular-sheaf resolution works with every coefficient
module. Comparing it with an injective resolution gives ordinary Betti
cohomology with that coefficient module, hence no positive cohomology
on a contractible space.
-/

namespace Mumford.ConstantModuleAcyclic

open CategoryTheory Limits Opposite TopologicalSpace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.LocallyZeroCochains
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open Mumford.RationalOpenCochainComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev AsSheaf (X : TopCat.{0}) := TopCat.Sheaf Coeff X

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

abbrev constantModule (X : TopCat.{0}) (M : Coeff) : AsSheaf X :=
  (constantSheaf (Opens.grothendieckTopology X) Coeff).obj M

private abbrev locallyConstant (X : TopCat.{0}) (M : Coeff) : AsSheaf X :=
  LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf M X

private def toLocallyConstant (X : TopCat.{0}) (M : Coeff) :
    (Functor.const (Opens X)ᵒᵖ).obj M ⟶ (locallyConstant X M).1 where
  app U := ModuleCat.ofHom {
    toFun := LocallyConstant.const U.unop
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro c
    rfl

private theorem toLocallyConstant_locallyInjective (X : TopCat.{0}) (M : Coeff) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (toLocallyConstant X M) where
  equalizerSieve_mem {U} a b h := by
    intro x hx
    refine ⟨U.unop, 𝟙 _, ?_, hx⟩
    exact congrArg (fun f : LocallyConstant U.unop M => f ⟨x, hx⟩) h

private theorem toLocallyConstant_locallySurjective (X : TopCat.{0}) (M : Coeff) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (toLocallyConstant X M) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff (toLocallyConstant X M)).2
  intro U f x hx
  let g : LocallyConstant U M := f
  obtain ⟨V, hVU, hxV, hV⟩ :=
    DeRham.Comparison.ConstantLocallyConstant.locallyConstant_exists_constant_neighborhood U g ⟨x, hx⟩
  refine ⟨V, hVU, ⟨g ⟨x, hx⟩, ?_⟩, hxV⟩
  apply LocallyConstant.ext
  intro y
  exact (hV y).symm

/-- The native constant sheaf agrees with the sheaf of locally constant
functions with the given rational coefficient module. -/
def constantModuleIso (X : TopCat.{0}) (M : Coeff) :
    constantModule X M ≅ locallyConstant X M := by
  let J := Opens.grothendieckTopology X
  let u := toLocallyConstant X M
  have hi : Presheaf.IsLocallyInjective J u := toLocallyConstant_locallyInjective X M
  have hs : Presheaf.IsLocallySurjective J u := toLocallyConstant_locallySurjective X M
  have h : IsIso ((presheafToSheaf J Coeff).map u) := (J.W_iff u).mp (J.W_of_isLocallyBijective u)
  exact asIso ((presheafToSheaf J Coeff).map u) ≪≫ (sheafificationIso (locallyConstant X M)).symm

/-- The isomorphism sends a sheafified constant to the actual constant
function on the chosen open. -/
theorem constantModuleIso_hom_toSheafify (X : TopCat.{0}) (M : Coeff) (V : Opens X) (m : M) :
    ((constantModuleIso X M).hom.hom.app (op V))
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj M)).app
        (op V) m) = LocallyConstant.const V m := by
  let J := Opens.grothendieckTopology X
  let u := toLocallyConstant X M
  let Y := locallyConstant X M
  have h : CategoryTheory.toSheafify J ((Functor.const (Opens X)ᵒᵖ).obj M) ≫
      (constantModuleIso X M).hom.hom = u := by
    change CategoryTheory.toSheafify J _ ≫
      (sheafifyMap J u ≫ (isoSheafify J Y.property).inv) = _
    rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
      ← isoSheafify_hom J Y.property, Iso.hom_inv_id, Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) m

private abbrev singularComplex (X : TopCat.{0}) (M : Coeff) :=
  CoefficientSingularSheafResolution.coefficientSingularSheafComplex M X

private def singularResolution (X : TopCat.{0}) (M : Coeff)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] :
    Comparison.Betti.ResolutionExactImage.Data (constantModule X M) := by
  let K := singularComplex X M
  let e : constantModule X M ≅ K.cycles 0 := constantModuleIso X M ≪≫
    CoefficientSingularSheafResolution.coefficientLocallyConstantSheafZeroIso M X ≪≫ K.isoHomologyπ₀.symm
  let a := e.hom ≫ K.iCycles 0
  have h : a ≫ K.d 0 1 = 0 := by simp [a, Category.assoc, K.iCycles_d 0 1]
  let hker := K.cyclesIsKernel 0 1 ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
  refine ⟨K, a, h, IsLimit.ofIsoLimit hker (Fork.ext e.symm ?_), ?_⟩
  · exact e.inv_hom_id_assoc _
  · exact CoefficientSingularSheafResolution.coefficientSingularSheaf_exact M X

private theorem smallComparison (M : Coeff) (X : TopCat.{0}) (U : X → Opens X)
    (hU : ∀ x, x ∈ U x) :
    QuasiIso (DeRham.Comparison.SmallSingularCochains.smallSingularRestriction M X
      (fun x => (U x : Set X))) := by
  let R := (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).obj M
  let : DivisibleBy R ℤ :=
    { div := fun a n => ((n : ℚ)⁻¹) • (a : M)
      div_zero := by intro a; simp
      div_cancel := by
        intro n a hn
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul] }
  let : Injective R := IntegralCoefficientInjective.injective_intModule_of_divisible R
  exact SmallCochainComparison.smallSingularRestriction_quasiIso_of_injectiveRestriction X
    (fun x => (U x : Set X)) (algebraMap ℤ ℚ) M (fun x => (U x).isOpen) (fun x => ⟨x, hU x⟩)

private theorem locallyZero_acyclic (M : Coeff) (X : TopCat.{0}) :
    (locallyZeroSingularCochains M X).Acyclic := by
  let K := locallyZeroSingularCochains M X
  let i := locallyZeroSingularInclusion M X
  intro k
  cases k with
  | zero =>
    apply (K.exactAt_iff' 0 0 1 (by simp) (by simp)).2
    apply (ShortComplex.moduleCat_exact_iff _).2
    intro z hz
    have hc : (Basic.singularCochains M X).d 0 1 (i.f 0 z) = 0 := by
      simpa only [map_zero] using LocalPrimitives.cochainMap_primitive i 0 z 0 hz
    obtain ⟨U, hU, hsmall⟩ := (isLocallyZeroSingularCochain_iff_smallRestriction M X 0 _).1
      (locallyZeroSingularInclusion_isLocallyZero M X 0 z)
    let r := DeRham.Comparison.SmallSingularCochains.smallSingularRestriction M X (fun x => (U x : Set X))
    have : QuasiIso r := smallComparison M X U hU
    have hz0 := SurjectiveQuasiIso.cochain_eq_zero_in_kernel_of_surjective_quasiIso r
      (smallSingularRestriction_f_surjective M X _) (i.f 0 z) hc hsmall
    have hzero : z = 0 := by
      apply locallyZeroSingularInclusion_f_injective M X 0
      change i.f 0 z = i.f 0 0
      rw [hz0, map_zero]
    refine ⟨0, ?_⟩
    change K.d 0 0 0 = z
    exact (K.d 0 0).hom.map_zero.trans hzero.symm
  | succ n =>
    apply (K.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).2
    apply (ShortComplex.moduleCat_exact_iff _).2
    intro z hz
    have hc : (Basic.singularCochains M X).d (n + 1) (n + 2) (i.f (n + 1) z) = 0 := by
      simpa only [map_zero] using LocalPrimitives.cochainMap_primitive i (n + 1) z 0 hz
    obtain ⟨U, hU, hsmall⟩ := (isLocallyZeroSingularCochain_iff_smallRestriction M X (n + 1) _).1
      (locallyZeroSingularInclusion_isLocallyZero M X (n + 1) z)
    let r := DeRham.Comparison.SmallSingularCochains.smallSingularRestriction M X (fun x => (U x : Set X))
    have : QuasiIso r := smallComparison M X U hU
    obtain ⟨b, hb, hbsmall⟩ := SurjectiveQuasiIso.exists_primitive_in_kernel_of_surjective_quasiIso r
      (smallSingularRestriction_f_surjective M X _) n (i.f (n + 1) z) hc hsmall
    obtain ⟨w, hw⟩ := exists_locallyZeroSingularLift M X n b
      ((isLocallyZeroSingularCochain_iff_smallRestriction M X n b).2 ⟨U, hU, hbsmall⟩)
    refine ⟨w, ?_⟩
    apply locallyZeroSingularInclusion_f_injective M X (n + 1)
    change i.f (n + 1) (K.d n (n + 1) w) = i.f (n + 1) z
    have hcomm := LocalPrimitives.cochainMap_primitive i n w (K.d n (n + 1) w) rfl
    exact hcomm.symm.trans ((congrArg ((Basic.singularCochains M X).d n (n + 1)) hw).trans hb)

private theorem openQuasiIso (M : Coeff) (X : TopCat.{0}) (U : Opens X)
    [ParacompactSpace U] [T2Space U] :
    QuasiIso (OpenSheafComparison.singularCochainsToOpenSheafSections M X U) := by
  let e := OpenSheafComparison.singularSheafOpenSectionsIso M X U
  have he : QuasiIso (OpenSheafComparison.singularCochainsToOpenSheafSections M X U ≫ e.hom) := by
    rw [show e = OpenSheafComparison.singularSheafOpenSectionsIso M X U from rfl,
      OpenSheafComparison.singularSheafOpenSectionsIso_unit]
    exact SurjectiveQuasiIso.quasiIso_of_surjective_of_acyclic_kernel (singularCochainsToSheafSections M (TopCat.of U))
      (ParacompactComparison.singularCochainsToSheafSections_surjective_of_paracompact M (TopCat.of U))
      (locallyZero_acyclic M (TopCat.of U))
  exact quasiIso_of_comp_right (OpenSheafComparison.singularCochainsToOpenSheafSections M X U) e.hom

/-- The cohomology of the actual section complex of a constant-sheaf
injective resolution agrees with constant-coefficient singular cohomology. -/
def sectionHomologyIso {X : TopCat.{0}} (M : Coeff) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantModule X M)) (U : Opens X) (n : ℕ) :
    (rationalSheafSectionsComplex U I.cocomplex).homology n ≅ Basic.singularCohomology M (TopCat.of U) n := by
  let K := singularResolution X M
  let f := Comparison.Betti.ResolutionExactImage.toInjective K I
  have hf : QuasiIso f := Comparison.Betti.ResolutionExactImage.toInjective_quasiIso K I
  have hsec := natSections_quasiIso f
    (CoefficientSingularSheafResolution.coefficientSingularSheaf_flasque M X)
    (fun i => by let := I.injective i; exact injective_isFlasque _) U
  let g := OpenSheafComparison.singularCochainsToOpenSheafSections M X U
  let : MetricSpace X := metrizableSpaceMetric X
  have hg : QuasiIso g := openQuasiIso M X U
  exact (isoOfQuasiIsoAt (((rationalSheafSections U).mapHomologicalComplex (.up ℕ)).map f) n).symm ≪≫
    (isoOfQuasiIsoAt g n).symm

#print axioms sectionHomologyIso

end

end Mumford.ConstantModuleAcyclic
