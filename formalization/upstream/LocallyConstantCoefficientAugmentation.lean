import MumfordUpstream.AbsoluteSingularCoefficientReadout
import MumfordUpstream.RationalSingularAugmentationPullback

/-! The locally constant augmentation changes coefficients by the same
pointwise inclusion as the ordinary singular cochain complex. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.RationalSingularAugmentationPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Augmentation
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev UQ := Mumford.RationalCoefficientSheaves.rationalSheafForget
private abbrev UC := sheafForget
private abbrev q (X : TopCat.{0}) := LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf Q X
private abbrev c (X : TopCat.{0}) := locallyConstantSheaf X
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev z := ComplexShape.up ℕ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev fQ (X : TopCat.{0}) := (UQ X).mapHomologicalComplex z
private abbrev fC (X : TopCat.{0}) := (UC X).mapHomologicalComplex z

/-- The actual field inclusion on locally constant functions. -/
def locallyConstantCoefficientInclusion (X : TopCat.{0}) : (UQ X).obj (q X) ⟶ (UC X).obj (c X) :=
  ⟨{
    app V := AddCommGrpCat.ofHom {
      toFun := fun s => LocallyConstant.map (algebraMap ℚ ℂ) s
      map_zero' := by apply LocallyConstant.ext; intro _; rfl
      map_add' := fun _ _ => by apply LocallyConstant.ext; intro _; exact map_add (algebraMap ℚ ℂ) _ _ }
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro s; apply LocallyConstant.ext; intro _; rfl }⟩

private theorem evalCoefficient (X : TopCat.{0}) (s : LocallyConstant X ℚ) :
    (rationalToComplexCochain X).f 0 (locallyConstantToSingularZero Q X s) =
      locallyConstantToSingularZero C X (LocallyConstant.map (algebraMap ℚ ℂ) s) := by
  apply OAI.AlgebraicTopology.Products.Cup.cochain_ext (TopCat.toSSet.obj X) C
  intro σ
  rw [rationalToComplexCochain_evaluation]
  let x := TopCat.toSSetObj₀Equiv σ
  have hQ := locallyConstantToSingularZero_apply Q X s x
  have hC := locallyConstantToSingularZero_apply C X (LocallyConstant.map (algebraMap ℚ ℂ) s) x
  rw [show x = TopCat.toSSetObj₀Equiv σ from rfl, singularZeroCochainPointIso_apply_simplex] at hQ hC
  rw [← Coefficients.degreewiseFunctionIso_hom_apply,← Coefficients.degreewiseFunctionIso_hom_apply]
  exact (congrArg (algebraMap ℚ ℂ) hQ).trans hC.symm

theorem locallyConstantCoefficientInclusion_augmentation (X : TopCat.{0}) :
    (UQ X).map (rationalSingularAugmentation X) ≫ (rationalToComplexSingularSheafMap X).f 0 =
      locallyConstantCoefficientInclusion X ≫ (UC X).map (SheafResolution.locallyConstantSingularSheafAugmentation X) := by
  apply (TopCat.Sheaf.forget Ab X).map_injective
  apply NatTrans.ext
  funext V
  let a := (LocallyConstantModuleSheaf.coefficientLocallyConstantAugmentation Q X).app V
  let b := (Augmentation.Comparison.locallyConstantSingularAugmentation X).app V
  let u := (toSheafify (J X) (singularCochainDegreePresheaf Q X 0)).app V
  let v := (toSheafify (J X) (singularCochainDegreePresheaf C X 0)).app V
  let g := ((rationalToComplexSingularSheafMap X).f 0).hom.app V
  let r := (rationalToComplexCochain (TopCat.of V.unop)).f 0
  let e := (locallyConstantCoefficientInclusion X).hom.app V
  have hu := congrArg (fun f => f.app V) (rationalSingularAugmentation_hom X)
  have hv := congrArg (fun f => f.app V) (SheafResolution.locallyConstantSingularSheafAugmentation_hom X)
  have hg := congrArg (fun f => f.app V) (rationalToComplexSingularSheafMap_unit X 0)
  apply ConcreteCategory.hom_ext
  intro s
  have hu' := ConcreteCategory.congr_hom hu s
  have hv' := ConcreteCategory.congr_hom hv (e s)
  have hg' := ConcreteCategory.congr_hom hg (a s)
  change _ = u (a s) at hu'
  change _ = v (b (e s)) at hv'
  change g (u (a s)) = v (r (a s)) at hg'
  change g ((rationalSingularAugmentation X).hom.app V s) =
    (SheafResolution.locallyConstantSingularSheafAugmentation X).hom.app V (e s)
  rw [hu',hv',hg']
  exact congrArg v (evalCoefficient (TopCat.of V.unop) s)

#print axioms locallyConstantCoefficientInclusion_augmentation

variable (X : TopCat.{0}) [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X]

private abbrev single (L : A X) : CochainComplex.Plus (A X) :=
  ⟨((CochainComplex.single₀ (A X)).obj L).extend e,⟨0,inferInstance⟩⟩
abbrev rationalLocallyConstantComplex := single X ((UQ X).obj (q X))
abbrev complexLocallyConstantComplex := single X ((UC X).obj (c X))
private abbrev Qplus := rationalLocallyConstantComplex
private abbrev Cplus := complexLocallyConstantComplex

private abbrev qAug := cochainAugmentation (rationalSingularResolution X)
private abbrev cAug := SheafResolution.singularSheafResolutionMap X
private abbrev Qaugment :
    (CochainComplex.single₀ (A X)).obj ((UQ X).obj (q X)) ⟶ (fQ X).obj (rationalSingularResolution X).complex :=
  (singleMapHomologicalComplex (UQ X) z 0).inv.app (q X) ≫ (fQ X).map (qAug X)
private abbrev Caugment :
    (CochainComplex.single₀ (A X)).obj ((UC X).obj (c X)) ⟶ (fC X).obj (SheafResolution.singularSheafComplex X) :=
  (singleMapHomologicalComplex (UC X) z 0).inv.app (c X) ≫ (fC X).map (cAug X)

/-- Augmentation of the additive rational singular complex by the
underlying locally constant rational sheaf. -/
def absoluteRationalAugmentation : Qplus X ⟶ absoluteAdditiveSingularComplex X ℚ :=
  ⟨extendMap (Qaugment X) e⟩

/-- Augmentation of the additive complex singular complex by the
underlying locally constant complex sheaf. -/
def absoluteComplexAugmentation : Cplus X ⟶ absoluteAdditiveSingularComplex X ℂ :=
  ⟨extendMap (Caugment X) e⟩

private theorem qAug_quasiIso : QuasiIso (qAug X) := by
  let R := rationalSingularResolution X
  let I := injectiveResolution (q X)
  let f := toInjective R I
  have hf : QuasiIso f := toInjective_quasiIso R I
  have h : QuasiIso (qAug X ≫ f) := (toInjective_normalization R I).symm ▸ I.quasiIso
  exact quasiIso_of_comp_right (qAug X) f

private theorem Qaugment_quasiIso : QuasiIso (Qaugment X) := by
  let : QuasiIso (qAug X) := qAug_quasiIso X
  infer_instance

private theorem Caugment_quasiIso : QuasiIso (Caugment X) := by
  let : QuasiIso (cAug X) := SheafResolution.quasiIso_singularSheafResolutionMap X
  infer_instance

theorem absoluteRationalAugmentation_quasiIso : QuasiIso (absoluteRationalAugmentation X).hom :=
  (quasiIso_extendMap_iff _ _).mpr (Qaugment_quasiIso X)

omit [LocallyPathConnectedSpace X] in
theorem absoluteComplexAugmentation_quasiIso : QuasiIso (absoluteComplexAugmentation X).hom :=
  (quasiIso_extendMap_iff _ _).mpr (Caugment_quasiIso X)

private theorem augmentSquare :
    Qaugment X ≫ rationalToComplexSingularSheafMap X =
      (CochainComplex.single₀ (A X)).map (locallyConstantCoefficientInclusion X) ≫ Caugment X := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
    let p := singleObjXSelf z 0 ((UQ X).obj (q X))
    let q₀ := singleObjXSelf z 0 ((UC X).obj (c X))
    let f := locallyConstantCoefficientInclusion X
    let r := rationalSingularAugmentation X
    let s := SheafResolution.locallyConstantSingularSheafAugmentation X
    let x := singleObjXSelf z 0 (q X)
    let y := singleObjXSelf z 0 (c X)
    have hr : (qAug X).f 0 = x.hom ≫ r := rfl
    have hs : (cAug X).f 0 = y.hom ≫ s := SheafResolution.singularSheafResolutionMap_f_zero X
    have hu : (Qaugment X).f 0 = p.hom ≫ (UQ X).map r := by
      change ((singleMapHomologicalComplex (UQ X) z 0).inv.app (q X)).f 0 ≫ (UQ X).map ((qAug X).f 0) = _
      rw [singleMapHomologicalComplex_inv_app_self,hr,Category.assoc,← Functor.map_comp,x.inv_hom_id_assoc]
    have hv : (Caugment X).f 0 = q₀.hom ≫ (UC X).map s := by
      change ((singleMapHomologicalComplex (UC X) z 0).inv.app (c X)).f 0 ≫ (UC X).map ((cAug X).f 0) = _
      rw [singleMapHomologicalComplex_inv_app_self,hs,Category.assoc,← Functor.map_comp,y.inv_hom_id_assoc]
    change (Qaugment X).f 0 ≫ (rationalToComplexSingularSheafMap X).f 0 =
      ((CochainComplex.single₀ (A X)).map f).f 0 ≫ (Caugment X).f 0
    rw [hu,hv,single_map_f_self]
    change (p.hom ≫ (UQ X).map r) ≫ (rationalToComplexSingularSheafMap X).f 0 =
      (p.hom ≫ f ≫ q₀.inv) ≫ q₀.hom ≫ (UC X).map s
    simp only [Category.assoc,q₀.inv_hom_id_assoc]
    exact congrArg (p.hom ≫ ·) (locallyConstantCoefficientInclusion_augmentation X)
  | succ n =>
    exact (isZero_single_obj_X z 0 ((UQ X).obj (q X)) (n+1) (Nat.succ_ne_zero n)).eq_of_src _ _

def absoluteLocallyConstantCoefficient : Qplus X ⟶ Cplus X :=
  ⟨extendMap ((CochainComplex.single₀ (A X)).map (locallyConstantCoefficientInclusion X)) e⟩

theorem absoluteLocallyConstantCoefficient_augmentation :
    absoluteRationalAugmentation X ≫ absoluteAdditiveSingularCoefficient X =
      absoluteLocallyConstantCoefficient X ≫ absoluteComplexAugmentation X := by
  apply (CochainComplex.Plus.ι (A X)).map_injective
  change extendMap (Qaugment X) e ≫ extendMap (rationalToComplexSingularSheafMap X) e =
    extendMap ((CochainComplex.single₀ (A X)).map (locallyConstantCoefficientInclusion X)) e ≫
      extendMap (Caugment X) e
  rw [← extendMap_comp,← extendMap_comp,augmentSquare]

#print axioms absoluteLocallyConstantCoefficient_augmentation

/-- Scalar multiplication on the underlying complex locally constant
sheaf. -/
def locallyConstantComplexScalar (a : ℂ) : (UC X).obj (c X) ⟶ (UC X).obj (c X) :=
  (UC X).map (ComplexCochainScalar.complexSheafScalar X (c X) a)

def absoluteLocallyConstantComplexScalar (a : ℂ) : Cplus X ⟶ Cplus X :=
  ⟨extendMap ((CochainComplex.single₀ (A X)).map (locallyConstantComplexScalar X a)) e⟩

theorem absoluteLocallyConstantComplexScalar_augmentation (a : ℂ) :
    absoluteComplexAugmentation X ≫ absoluteAdditiveSingularScalar X a =
      absoluteLocallyConstantComplexScalar X a ≫ absoluteComplexAugmentation X := by
  let l := ComplexCochainScalar.complexSheafScalar X (c X) a
  let K := SheafResolution.singularSheafComplex X
  let r := ComplexCochainScalar.complexSheafComplexScalar X K a
  let u := cAug X
  let w := (CochainComplex.single₀ (X.Sheaf (ModuleCat.{0} ℂ))).map l
  have hw : u ≫ r = w ≫ u := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero =>
      change u.f 0 ≫ ComplexCochainScalar.complexSheafScalar X (K.X 0) a = w.f 0 ≫ u.f 0
      rw [show w.f 0 = ((singleObjXSelf z 0 (c X)).hom ≫ l ≫ (singleObjXSelf z 0 (c X)).inv)
        from single_map_f_self _ _ _]
      have h := ComplexCochainScalar.complexSheafScalar_naturality
        ((singleObjXSelf z 0 (c X)).hom : _ ⟶ c X) a
      change (singleObjXSelf z 0 (c X)).hom ≫ l =
        ComplexCochainScalar.complexSheafScalar X _ a ≫ (singleObjXSelf z 0 (c X)).hom at h
      simp only [← Category.assoc,h]
      rw [Category.assoc _ (singleObjXSelf z 0 (c X)).hom _,
        (singleObjXSelf z 0 (c X)).hom_inv_id,Category.comp_id]
      exact ComplexCochainScalar.complexSheafScalar_naturality (u.f 0) a
    | succ n =>
      exact (isZero_single_obj_X z 0 (c X) (n+1) (Nat.succ_ne_zero n)).eq_of_src _ _
  let p := (singleMapHomologicalComplex (UC X) z 0).inv.app (c X)
  have hp := (singleMapHomologicalComplex (UC X) z 0).inv.naturality l
  change ((CochainComplex.single₀ (A X)).map (locallyConstantComplexScalar X a)) ≫ p =
    p ≫ (fC X).map w at hp
  apply (CochainComplex.Plus.ι (A X)).map_injective
  change extendMap (p ≫ (fC X).map u) e ≫ extendMap ((fC X).map r) e =
    extendMap ((CochainComplex.single₀ (A X)).map (locallyConstantComplexScalar X a)) e ≫
      extendMap (p ≫ (fC X).map u) e
  rw [← extendMap_comp,← extendMap_comp,Category.assoc,← (fC X).map_comp,hw,
    (fC X).map_comp,← Category.assoc,← hp,Category.assoc]

#print axioms absoluteLocallyConstantComplexScalar_augmentation

end
end MumfordUpstream
