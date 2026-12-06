import MumfordUpstream.ComplexSupportInjective
import MumfordUpstream.ComplexSingularSupportForget
import MumfordUpstream.FlasqueSupportNormalization
import OAI.AlgebraicTopology.Cohomology.Singular.SheafResolution
import OAI.AlgebraicTopology.Cohomology.Singular.SupportedRelativeComparison
import OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution
import OAI.AlgebraicTopology.Support.FlasqueComparison

/-! The genuine complex singular complex and the ambient injective
resolution identify over the same derived supported constant sheaf. -/

namespace MumfordUpstream.ComplexSingularSupportDerived

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.ComplexSingularSupportForget
open MumfordUpstream.FlasqueSupportNormalization
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.Cohomology.Singular DeRham.Comparison.ConstantLocallyConstant
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 40000

private abbrev C := ModuleCat.{0} ℂ
private abbrev M := ModuleCat.of ℂ ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev emb := ComplexShape.embeddingUpNat
private abbrev UC : C ⥤ Ab := forget₂ _ _
private abbrev Gc (X : TopCat.{0}) := (sheafForget X).mapHomologicalComplex (.up ℕ)
private abbrev K (X : TopCat.{0}) := (Gc X).obj (SheafResolution.singularSheafComplex X)

local instance moduleSheafify (X : TopCat.{0}) : HasSheafify (J X) C := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _

private abbrev coeff (X : TopCat.{0}) := (constantSheaf (J X) Ab).obj (AddCommGrpCat.of ℂ)
private abbrev one (X : TopCat.{0}) := (CochainComplex.single₀ (A X)).obj (coeff X)
private abbrev H (X : TopCat.{0}) (U : Opens X) := sheafSectionsSupportedOutside X U
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)

local instance supportAdditive (X : TopCat.{0}) (U : Opens X) :
    (H X U).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).1
    rw [Preadditive.add_comp]
    simp [H, sheafSectionsSupportedOutside, Preadditive.comp_add]

private def constantIso (X : TopCat.{0}) :
    coeff X ≅ (sheafForget X).obj (DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf X) := by
  let L := (sheafForget X).obj (DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf X)
  let T := (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of ℂ)
  let e : T ⟶ L.presheaf := Functor.whiskerRight (constantToLocallyConstant X) UC
  let : Presheaf.IsLocallyInjective (J X) e := by
    constructor
    intro U a b hab
    exact (constantToLocallyConstant_isLocallyInjective X).equalizerSieve_mem a b hab
  let : Presheaf.IsLocallySurjective (J X) e := by
    constructor
    intro U a
    exact (constantToLocallyConstant_isLocallySurjective X).imageSieve_mem a
  let P := presheafToSheaf (J X) Ab
  have hIso : IsIso (P.map e) :=
    ((J X).W_iff e).mp ((J X).W_of_isLocallyBijective e)
  exact (@asIso _ _ _ _ (P.map e) hIso) ≪≫ (sheafificationIso L).symm

private def aug (X : TopCat.{0}) : one X ⟶ K X :=
  ((CochainComplex.single₀ _).map (constantIso X).hom ≫
    (HomologicalComplex.singleMapHomologicalComplex (sheafForget X) (.up ℕ) 0).inv.app _) ≫
      (Gc X).map (SheafResolution.singularSheafResolutionMap X)

/-- The degree-zero constant sheaf in the actual additive comparison. -/
abbrev complexSingularConstantIso (X : TopCat.{0}) := constantIso X

/-- The original nonnegative constant augmentation before restriction to
support or extension to integer cochain degrees. -/
abbrev complexSingularAugmentationNat (X : TopCat.{0}) := aug X

theorem complexSingularConstantIso_unit (X : TopCat.{0}) :
    toSheafify (J X) ((Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of ℂ)) ≫
      (complexSingularConstantIso X).hom.hom =
      Functor.whiskerRight (constantToLocallyConstant X) UC := by
  let L := (sheafForget X).obj (DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf X)
  let P := (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of ℂ)
  let t : P ⟶ L.presheaf := Functor.whiskerRight (constantToLocallyConstant X) UC
  let f := (presheafToSheaf (J X) Ab).map t
  let d := sheafificationIso L
  have h₁ : toSheafify (J X) P ≫ f.hom = t ≫ d.hom.hom :=
    (toSheafify_naturality (J X) t).symm
  have h₂ : d.hom.hom ≫ d.inv.hom = 𝟙 _ :=
    congrArg (TopCat.Sheaf.forget Ab X).map d.hom_inv_id
  change toSheafify (J X) P ≫ (f.hom ≫ d.inv.hom) = t
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d.inv.hom) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) h₂).trans (Category.comp_id t))))

theorem complexSingularAugmentationNat_f_zero (X : TopCat.{0}) :
    (complexSingularAugmentationNat X).f 0 =
      (complexSingularConstantIso X).hom ≫ (sheafForget X).map
        (SheafResolution.locallyConstantSingularSheafAugmentation X) := by
  simp only [complexSingularAugmentationNat,aug,HomologicalComplex.comp_f,
    CochainComplex.single₀_map_f_zero,HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    CochainComplex.single₀ObjXSelf,Iso.refl_hom,Iso.refl_inv,
    Category.id_comp,Functor.mapHomologicalComplex_map_f,
    SheafResolution.singularSheafResolutionMap,CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  let L := DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf X
  let a := (sheafForget X).map (SheafResolution.locallyConstantSingularSheafAugmentation X)
  let t := (constantIso X).hom
  change (t ≫ (sheafForget X).map (𝟙 L)) ≫ a = t ≫ a
  exact congrArg (· ≫ a) ((congrArg (t ≫ ·) ((sheafForget X).map_id L)).trans (Category.comp_id t))

#print axioms complexSingularConstantIso_unit
#print axioms complexSingularAugmentationNat_f_zero

private theorem aug_quasiIso (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :
    QuasiIso (aug X) := by
  let a := SheafResolution.singularSheafResolutionMap X
  let : QuasiIso a := SheafResolution.quasiIso_singularSheafResolutionMap X
  let e₁ := (CochainComplex.single₀ (A X)).map (constantIso X).hom
  let P := DeRham.Comparison.LocallyConstantSheaf.locallyConstantSheaf X
  let e₂ := (HomologicalComplex.singleMapHomologicalComplex (sheafForget X) (.up ℕ) 0).inv.app P
  let e₃ := (Gc X).map a
  let : QuasiIso e₃ := inferInstanceAs (QuasiIso ((Gc X).map a))
  exact quasiIso_comp (e₁ ≫ e₂) e₃

private abbrev Kplus (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨(K X).extend emb, ⟨0,inferInstance⟩⟩
private abbrev Iplus (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨complexConstantInjectiveComplex X, ⟨0,complexConstantInjectiveComplex_isStrictlyGE X⟩⟩
private abbrev OnePlus (X : TopCat.{0}) : CochainComplex.Plus (A X) :=
  ⟨(one X).extend emb, ⟨0,inferInstance⟩⟩
private abbrev Aplus (X : TopCat.{0}) : OnePlus X ⟶ Kplus X :=
  ⟨HomologicalComplex.extendMap (aug X) emb⟩
private abbrev Iaug (X : TopCat.{0}) : OnePlus X ⟶ Iplus X :=
  ⟨ComplexSupportInjective.constantAugmentation X⟩

/-- The unshifted models and augmentations used by the actual
ordinary localization comparison. -/
abbrev complexSingularAbsoluteNatComplex (X : TopCat.{0}) := K X
abbrev complexSingularAbsoluteComplex (X : TopCat.{0}) := Kplus X
abbrev complexSingularConstantComplex (X : TopCat.{0}) := OnePlus X
abbrev complexSingularAugmentation (X : TopCat.{0}) := Aplus X

private theorem ambientInjectiveAugmentation_quasiIso (X : TopCat.{0}) : QuasiIso (Iaug X).hom := by
  let i := Sheaf.OpenInjectiveResolution.TopCat.ambientConstantInjectiveResolution X (AddCommGrpCat.of ℂ)
  exact (HomologicalComplex.quasiIso_extendMap_iff i.ι emb).mpr i.quasiIso

private theorem singularFlasque (X : TopCat.{0}) [MetrizableSpace X] :
    ∀ n, TopCat.Sheaf.IsFlasque ((Kplus X).obj.X n) := by
  apply Sheaf.FlasqueExtendNat.TopCat.extendNat_term_isFlasque
  intro n
  let S := SheafResolution.singularSheafComplex X
  let : TopCat.Sheaf.IsFlasque (S.X n) := SheafFlasque.sheafifiedSingularCochains_isFlasque_of_metrizable M X n
  exact sheafForgetFlasque (S.X n)

/-- This derived isomorphism uses the same constant augmentation in both
flasque realizations. No new choice of comparison of resolutions is made. -/
def complexSingularSupportDerivedIso (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    [MetrizableSpace X] (U : Opens X) :
    (Q X).obj ((H X U).mapCochainComplexPlus.obj (Kplus X)) ≅
      (Q X).obj ((H X U).mapCochainComplexPlus.obj (Iplus X)) := by
  let F := H X U
  let R := F.rightDerivedFunctorPlus
  let a := Aplus X
  let b := Iaug X
  have ha : QuasiIso a.hom := (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (aug_quasiIso X)
  have hb : QuasiIso b.hom := ambientInjectiveAugmentation_quasiIso X
  let ea := @asIso _ _ _ _ ((Q X).map a)
    (Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) a ha)
  let eb := @asIso _ _ _ _ ((Q X).map b)
    (Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) b hb)
  let e₀ := @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app (Kplus X))
    (supportedUnit_isIso_of_flasque X U (Kplus X) 0 (singularFlasque X))
  have hI : ∀ n, TopCat.Sheaf.IsFlasque ((Iplus X).obj.X n) := fun n => by
    let : Injective ((Iplus X).obj.X n) := complexConstantInjectiveComplex_injective X n
    exact Sheaf.InjectiveFlasque.TopCat.injective_isFlasque X _
  let e₁ := @asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app (Iplus X))
    (supportedUnit_isIso_of_flasque X U (Iplus X) 0 hI)
  exact e₀ ≪≫ R.mapIso (ea.symm ≪≫ eb) ≪≫ e₁.symm

theorem complexSingularSupportDerivedIso_natural (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    [MetrizableSpace X] (U : Opens X)
    (c : OnePlus X ⟶ OnePlus X) (s : Kplus X ⟶ Kplus X) (t : Iplus X ⟶ Iplus X)
    (hs : Aplus X ≫ s = c ≫ Aplus X) (ht : Iaug X ≫ t = c ≫ Iaug X) :
    (Q X).map ((H X U).mapCochainComplexPlus.map s) ≫ (complexSingularSupportDerivedIso X U).hom =
      (complexSingularSupportDerivedIso X U).hom ≫ (Q X).map ((H X U).mapCochainComplexPlus.map t) := by
  let F := H X U
  let r := F.rightDerivedFunctorPlus
  let η := F.rightDerivedFunctorPlusUnit
  let q := Q X
  let a := Aplus X
  let b := Iaug X
  have ha : QuasiIso a.hom := (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (aug_quasiIso X)
  have hb : QuasiIso b.hom := ambientInjectiveAugmentation_quasiIso X
  let ea := @asIso _ _ _ _ (q.map a)
    (Localization.inverts q (CochainComplex.Plus.quasiIso _) a ha)
  let eb := @asIso _ _ _ _ (q.map b)
    (Localization.inverts q (CochainComplex.Plus.quasiIso _) b hb)
  have hI : ∀ n, TopCat.Sheaf.IsFlasque ((Iplus X).obj.X n) := fun n => by
    let : Injective ((Iplus X).obj.X n) := complexConstantInjectiveComplex_injective X n
    exact Sheaf.InjectiveFlasque.TopCat.injective_isFlasque X _
  let j := @asIso _ _ _ _ (η.app (Iplus X))
    (supportedUnit_isIso_of_flasque X U (Iplus X) 0 hI)
  let i := ea.symm ≪≫ eb
  have hqa : ea.hom ≫ q.map s = q.map c ≫ ea.hom := by
    change q.map a ≫ q.map s = q.map c ≫ q.map a
    rw [← q.map_comp,← q.map_comp,hs]
  have hqb : eb.hom ≫ q.map t = q.map c ≫ eb.hom := by
    change q.map b ≫ q.map t = q.map c ≫ q.map b
    rw [← q.map_comp,← q.map_comp,ht]
  have hi : q.map s ≫ i.hom = i.hom ≫ q.map t := by
    change q.map s ≫ ea.inv ≫ eb.hom = (ea.inv ≫ eb.hom) ≫ q.map t
    apply (cancel_epi ea.hom).mp
    rw [← Category.assoc ea.hom,hqa]
    simp only [Category.assoc,ea.hom_inv_id_assoc,hqb]
  have hs₀ : q.map (F.mapCochainComplexPlus.map s) ≫ η.app (Kplus X) =
    η.app (Kplus X) ≫ r.map (q.map s) := η.naturality s
  have ht₀ : q.map (F.mapCochainComplexPlus.map t) ≫ j.hom =
    j.hom ≫ r.map (q.map t) := η.naturality t
  change q.map (F.mapCochainComplexPlus.map s) ≫ (η.app (Kplus X) ≫ r.map i.hom ≫ j.inv) =
    (η.app (Kplus X) ≫ r.map i.hom ≫ j.inv) ≫ q.map (F.mapCochainComplexPlus.map t)
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc,j.inv_hom_id,ht₀,j.inv_hom_id_assoc,Category.comp_id]
  rw [← Category.assoc (q.map (F.mapCochainComplexPlus.map s)),hs₀,Category.assoc]
  have h := (r.map_comp (q.map s) i.hom).symm.trans
    ((congrArg r.map hi).trans (r.map_comp i.hom (q.map t)))
  exact congrArg (η.app (Kplus X) ≫ ·) (congrArg (r.map (q.map s) ≫ ·)
    (Category.comp_id (r.map i.hom)) |>.trans h)

#print axioms complexSingularSupportDerivedIso_natural

/-- The actual ambient injective support cohomology sheaf is computed by
the native complex supported singular cochains. -/
def complexSingularSupportedCohomologyIso (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    [MetrizableSpace X] (U : Opens X) (n : ℕ) :
    (sheafForget X).obj ((supportedSingularSheafComplex M X U).homology n) ≅
      ((H X U).mapCochainComplexPlus.obj (Iplus X)).obj.homology (n : ℤ) := by
  let S := supportedSingularSheafComplex M X U
  let K' := (Gc X).obj S
  let F := H X U
  let b := supportedForgetCochainIso U (SheafResolution.singularSheafComplex X)
  let p := (ComplexShape.embeddingUpNat.extendFunctor (A X)).mapIso b
  let q := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso F (K X) emb
  let a := p ≪≫ q.symm
  let Y := F.mapCochainComplexPlus.obj (Kplus X)
  let Z := F.mapCochainComplexPlus.obj (Iplus X)
  let h := DerivedCategory.homologyFunctorFactors (A X) (n : ℤ)
  let c := complexSingularSupportDerivedIso X U
  exact ((S.sc n).mapHomologyIso (sheafForget X)).symm ≪≫
    (K'.extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl).symm ≪≫
    (HomologicalComplex.homologyFunctor (A X) (.up ℤ) (n : ℤ)).mapIso a ≪≫
    (h.app Y.obj).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor (A X) (n : ℤ)).mapIso c ≪≫ h.app Z.obj

#print axioms complexSingularSupportDerivedIso
#print axioms complexSingularSupportedCohomologyIso

private theorem singularAugmentation_mono (X : TopCat.{0}) :
    Mono (SheafResolution.singularSheafResolutionMap X) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  cases n with
  | zero =>
    rw [SheafResolution.singularSheafResolutionMap_f_zero]
    exact SheafResolution.locallyConstantSingularSheafAugmentation_mono X
  | succ n =>
    exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n)).mono _

private theorem additiveAugmentation_mono (X : TopCat.{0}) :
    Mono (aug X) := by
  let S := SheafResolution.singularSheafResolutionMap X
  let : Mono S := singularAugmentation_mono X
  let F := Gc X
  have h : Mono (F.map S) := Functor.map_mono F S
  unfold aug
  infer_instance

private instance plusAugmentMono (X : TopCat.{0}) : Mono (Aplus X).hom := by
  let : Mono (aug X) := additiveAugmentation_mono X
  exact OAI.Algebra.Homology.LiftToInjective.CochainComplex.mono_extendMap_nat (aug X)

private instance plusAugmentQuasiIso (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :
    QuasiIso (Aplus X).hom :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (aug_quasiIso X)

/-- The comparison with the ambient injective resolution fixes the
actual constant-sheaf augmentation on the nose. -/
def complexSingularToInjective (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :
    (Kplus X).obj ⟶ complexConstantInjectiveComplex X :=
  OAI.Algebra.Homology.LiftToInjective.CochainComplex.liftToInjective
    (Aplus X).hom (Iaug X).hom (complexConstantInjectiveComplex_injective X)

theorem complexSingularToInjective_augments (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :
    (Aplus X).hom ≫ complexSingularToInjective X = (Iaug X).hom :=
  OAI.Algebra.Homology.LiftToInjective.CochainComplex.comp_liftToInjective
    (Aplus X).hom (Iaug X).hom (complexConstantInjectiveComplex_injective X)

instance complexSingularToInjective_quasiIso (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :
    QuasiIso (complexSingularToInjective X) := by
  have h : QuasiIso ((Aplus X).hom ≫ complexSingularToInjective X) := by
    rw [complexSingularToInjective_augments]
    exact ambientInjectiveAugmentation_quasiIso X
  exact quasiIso_of_comp_left (Aplus X).hom (complexSingularToInjective X)

private abbrev comparisonPlus (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :
    Kplus X ⟶ Iplus X := ⟨complexSingularToInjective X⟩

/-- On supported cochains, the explicit injective lift is the normalized
derived comparison supplied by the two constant augmentations. -/
theorem complexSingularSupportDerivedIso_hom_eq (X : TopCat.{0})
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (U : Opens X) :
    (complexSingularSupportDerivedIso X U).hom =
      (Q X).map ((H X U).mapCochainComplexPlus.map (comparisonPlus X)) := by
  let F := H X U
  let R := F.rightDerivedFunctorPlus
  let a := Aplus X
  let b := Iaug X
  let c := comparisonPlus X
  let ν := F.rightDerivedFunctorPlusUnit
  let q := Q X
  have hcomp : a ≫ c = b := by
    apply (CochainComplex.Plus.ι (A X)).map_injective
    exact complexSingularToInjective_augments X
  have hqa : IsIso (q.map a) :=
    Localization.inverts q (CochainComplex.Plus.quasiIso _) a (plusAugmentQuasiIso X)
  let eₐ := @asIso _ _ _ _ (q.map a) hqa
  have he : eₐ.inv ≫ q.map b = q.map c := by
    rw [← hcomp, Functor.map_comp]
    exact eₐ.inv_hom_id_assoc _
  have hK : IsIso (ν.app (Kplus X)) :=
    supportedUnit_isIso_of_flasque X U (Kplus X) 0 (singularFlasque X)
  have hIflare (n : ℤ) : TopCat.Sheaf.IsFlasque ((Iplus X).obj.X n) :=
    Sheaf.InjectiveFlasque.TopCat.injective_isFlasque X _
  have hI : IsIso (ν.app (Iplus X)) :=
    supportedUnit_isIso_of_flasque X U (Iplus X) 0 hIflare
  let e₁ := @asIso _ _ _ _ (ν.app (Iplus X)) hI
  have hn : q.map (F.mapCochainComplexPlus.map c) ≫ e₁.hom =
      ν.app (Kplus X) ≫ R.map (q.map c) := ν.naturality c
  change ν.app (Kplus X) ≫ R.map (eₐ.inv ≫ q.map b) ≫ e₁.inv =
    q.map (F.mapCochainComplexPlus.map c)
  rw [he, ← Category.assoc, ← hn, Category.assoc, e₁.hom_inv_id]
  exact Category.comp_id (q.map (F.mapCochainComplexPlus.map c))

/-- Comparing the actual flasque and injective models of the constant
sheaf preserves the ordinary localization connecting on every open. -/
theorem complexSingularToInjective_connecting (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    [MetrizableSpace X] (U V : Opens X) (_n : ℤ) :
    let s := DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex X U V (Kplus X).obj
    let t := DerivedSectionsLocalization.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex X U V (Iplus X).obj
    let F := (DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation X V).mapHomologicalComplex (.up ℤ)
    let φ := F.mapShortComplex.map
        (FlasqueComparison.TopCat.Sheaf.supportRestrictionComplexShortComplexMap X U (complexSingularToInjective X))
    let h₁ : s.ShortExact :=
      FlasqueComparison.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque
        X U V _ (singularFlasque X)
    let h₂ : t.ShortExact :=
      FlasqueComparison.TopCat.Sheaf.supportRestrictionSectionsComplexShortComplex_shortExact_of_flasque
        X U V _ (fun n => Sheaf.InjectiveFlasque.TopCat.injective_isFlasque X _)
    h₁.δ _n (_n+1) rfl ≫ homologyMap φ.τ₁ (_n+1) =
      homologyMap φ.τ₃ _n ≫ h₂.δ _n (_n+1) rfl := by
  intros _ _ _ φ h₁ h₂
  exact HomologicalComplex.HomologySequence.δ_naturality φ h₁ h₂ _n (_n+1) rfl

#print axioms complexSingularToInjective_augments
#print axioms complexSingularSupportDerivedIso_hom_eq
#print axioms complexSingularToInjective_connecting

end
end MumfordUpstream.ComplexSingularSupportDerived

