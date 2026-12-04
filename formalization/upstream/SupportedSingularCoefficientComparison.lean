import MumfordUpstream.SingularCochainSheafCoefficientPullback
import MumfordUpstream.SupportedSingularSectionsPullback
import OAI.AlgebraicTopology.Support.SectionRestrictionCone

/-! # The two supported singular cochain models on actual open sections -/

namespace MumfordUpstream.SupportedSingularCoefficientComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.SingularCochainSheafCoefficientPullback
open MumfordUpstream.SingularSheafPullback MumfordUpstream.SupportedSingularSectionsPullback
open Mumford.RationalCoefficientSheaves
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev SA (X : TopCat.{0}) := SheafCochain.singularCochainSheafComplex ℚ X
private abbrev QA := UQ.mapHomologicalComplex (.up ℕ)
private abbrev Ev (X : TopCat.{0}) (W : Opens X) := (supportEvaluation X W).mapHomologicalComplex (.up ℕ)

/-- The cochain comparison after forgetting scalars, evaluated on an actual open. -/
def singularSectionCochainForgetIso (X : TopCat.{0}) (W : Opens X) :
    QA.obj (OpenSheafComparison.singularSheafSections Q X W) ≅ (Ev X W).obj (SA X) :=
  (Ev X W).mapIso (singularCochainComplexForgetIso X)

private abbrev restrictAb (X : TopCat.{0}) {U W : Opens X} (i : U ⟶ W) :=
  SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X (.up ℕ) (SA X) i

private theorem singularSectionCochainForgetIso_naturality (X : TopCat.{0}) {U W : Opens X} (i : U ⟶ W) :
    QA.map (OpenSheafComparison.singularSheafSectionsRestriction Q X i) ≫ (singularSectionCochainForgetIso X U).hom =
      (singularSectionCochainForgetIso X W).hom ≫ restrictAb X i := by
  apply HomologicalComplex.Hom.ext
  funext n
  let a := (singularCochainSheafForgetIso X n).hom.hom
  let G := ((rationalSheafForget X).obj
    ((SheafQuasiIso.sheafifiedCochainComplex (singularPresheafComplex Q X)).X n)).obj
  change G.map i.op ≫ a.app (op U) = a.app (op W) ≫ ((SA X).X n).obj.map i.op
  exact a.naturality i.op

private abbrev SAb (X : TopCat.{0}) (O : Opens X) :=
  ((sheafSectionsSupportedOutside X O).mapHomologicalComplex (.up ℕ)).obj (SA X)
private abbrev incl (X : TopCat.{0}) (O : Opens X) :=
  ((sheafSectionsSupportedOutsideInclusion X O).mapHomologicalComplex (.up ℕ)).app (SA X)
private abbrev sIncl (X : TopCat.{0}) (O W : Opens X) := (Ev X W).map (incl X O)
private abbrev cut {X : TopCat.{0}} (O W : Opens X) : W ⊓ O ⟶ W := homOfLE inf_le_left

private def supportedDegreeKernelIso (X : TopCat.{0}) (O W : Opens X) (n : ℕ) :
    ((Ev X W).obj (SAb X O)).X n ≅ (kernel (restrictAb X (cut O W))).X n :=
    DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso X O W ((SA X).X n) ≪≫
    (kernelCompMono _ (supportedOutsideIntersectionIso X O W ((SA X).X n)).hom).symm ≪≫
    kernelIsoOfEq (FlasqueSections.TopCat.Sheaf.toOpenRestrictionPushforward_intersection X O W ((SA X).X n)) ≪≫
    (PreservesKernel.iso (HomologicalComplex.eval Ab (.up ℕ) n) (restrictAb X (cut O W))).symm

private theorem supportedDegreeKernelIso_ι (X : TopCat.{0}) (O W : Opens X) (n : ℕ) :
    (supportedDegreeKernelIso X O W n).hom ≫ (kernel.ι (restrictAb X (cut O W))).f n = (sIncl X O W).f n := by
  let j := PreservesKernel.iso (HomologicalComplex.eval Ab (.up ℕ) n) (restrictAb X (cut O W))
  have h : j.hom ≫ kernel.ι ((restrictAb X (cut O W)).f n) = (kernel.ι (restrictAb X (cut O W))).f n :=
    kernelComparison_comp_ι _ _
  rw [← h]
  simp only [supportedDegreeKernelIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    j, Iso.inv_hom_id_assoc]
  simp [kernelCompMono, DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso]
  let F := (SA X).X n
  let r := F.obj.map (cut O W).op
  let q := (toOpenRestrictionPushforward X O).app F
  let E := supportEvaluation X W
  change kernelComparison q E ≫ kernel.lift r (kernel.ι (E.map q)) _ ≫ kernel.ι r =
    E.map (kernel.ι q)
  rw [kernel.lift_ι]
  exact kernelComparison_comp_ι q E

private def supportedAdditiveKernelIso (X : TopCat.{0}) (O W : Opens X) :
    (Ev X W).obj (SAb X O) ≅ kernel (restrictAb X (cut O W)) :=
  HomologicalComplex.Hom.isoOfComponents (supportedDegreeKernelIso X O W) (by
    intro i j _
    let v := kernel.ι (restrictAb X (cut O W))
    let s := sIncl X O W
    let p := supportedDegreeKernelIso X O W i
    let q := supportedDegreeKernelIso X O W j
    apply (cancel_mono (v.f j)).1
    change (p.hom ≫ (kernel (restrictAb X (cut O W))).d i j) ≫ v.f j =
      (((Ev X W).obj (SAb X O)).d i j ≫ q.hom) ≫ v.f j
    rw [Category.assoc, Category.assoc, supportedDegreeKernelIso_ι, ← v.comm]
    rw [← Category.assoc, supportedDegreeKernelIso_ι]
    exact s.comm i j)

/-- The actual supported module cochain sections, after forgetting scalars,
are identified with the supported additive singular cochain sections. -/
def supportedSingularSectionCochainForgetIso (X : TopCat.{0}) (O W : Opens X) :
    QA.obj (supportedSingularSheafSections Q X O W) ≅ (Ev X W).obj (SAb X O) :=
  let r := OpenSheafComparison.singularSheafSectionsRestriction Q X (cut O W)
  QA.mapIso (supportedSingularSheafSectionsIsoKernel Q X O W) ≪≫
    PreservesKernel.iso QA r ≪≫ kernel.mapIso _ _ (singularSectionCochainForgetIso X W)
      (singularSectionCochainForgetIso X (W ⊓ O)) (singularSectionCochainForgetIso_naturality X (cut O W)) ≪≫
    (supportedAdditiveKernelIso X O W).symm

/-- The supported-section coefficient comparison preserves the actual inclusion
of relative cochains into all cochains, under the absolute comparison. -/
theorem supportedSingularSectionCochainForgetIso_inclusion (X : TopCat.{0}) (O W : Opens X) :
    (supportedSingularSectionCochainForgetIso X O W).hom ≫ sIncl X O W =
      QA.map (supportedSingularSheafSectionsInclusion Q X O W) ≫ (singularSectionCochainForgetIso X W).hom := by
  let r := OpenSheafComparison.singularSheafSectionsRestriction Q X (cut O W)
  let s := restrictAb X (cut O W)
  let u := supportedSingularSheafSectionsIsoKernel Q X O W
  let v := PreservesKernel.iso QA r
  let a := singularSectionCochainForgetIso X W
  let b := singularSectionCochainForgetIso X (W ⊓ O)
  let p := kernel.mapIso (QA.map r) s a b (singularSectionCochainForgetIso_naturality X (cut O W))
  let q := supportedAdditiveKernelIso X O W
  have hq : q.hom ≫ kernel.ι s = sIncl X O W := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact supportedDegreeKernelIso_ι X O W n
  have hp : p.hom ≫ kernel.ι s = kernel.ι (QA.map r) ≫ a.hom := by
    simp only [p, kernel.mapIso_hom, kernel.map, kernel.lift_ι]
  have hv : v.hom ≫ kernel.ι (QA.map r) = QA.map (kernel.ι r) := kernelComparison_comp_ι r QA
  have hu : u.hom ≫ kernel.ι r = supportedSingularSheafSectionsInclusion Q X O W :=
    supportedSingularSheafSectionsIsoKernel_inclusion Q X O W
  change (QA.map u.hom ≫ v.hom ≫ p.hom ≫ q.inv) ≫ sIncl X O W = _
  rw [← hq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hp, reassoc_of% hv, ← QA.map_comp_assoc, hu, a]

private instance pushforward_additive {X Y : TopCat.{0}} (f : X ⟶ Y) : (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

private abbrev pullOpen {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) := (Opens.map f).obj W

/-- The actual pullback on sections of the additive singular cochain sheaf. -/
def additiveSingularSectionsPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) :
    (Ev Y W).obj (SA Y) ⟶ (Ev X (pullOpen f W)).obj (SA X) :=
  (Ev Y W).map (SheafCochainRestriction.singularRestrictionSheafComplex ℚ f)

private theorem additiveSingularSectionsPullback_restrict {X Y : TopCat.{0}} (f : X ⟶ Y) {U W : Opens Y}
    (i : U ⟶ W) : restrictAb Y i ≫ additiveSingularSectionsPullback f U =
      additiveSingularSectionsPullback f W ≫ restrictAb X ((Opens.map f).map i) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact (SheafCochainRestriction.singularRestrictionSheaf ℚ f n).hom.naturality i.op

private theorem singularSectionCochainForgetIso_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) :
    QA.map (singularSheafSectionsPullback Q f W) ≫ (singularSectionCochainForgetIso X (pullOpen f W)).hom =
      (singularSectionCochainForgetIso Y W).hom ≫ additiveSingularSectionsPullback f W := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact congrArg (fun z => z.hom.app (op W)) (singularCochainSheafForgetIso_pullback f n)

/-- The actual supported additive cochain pullback, defined on restriction kernels. -/
def additiveSupportedSectionsPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (O W : Opens Y) :
    (Ev Y W).obj (SAb Y O) ⟶ (Ev X (pullOpen f W)).obj (SAb X (pullOpen f O)) :=
  (supportedAdditiveKernelIso Y O W).hom ≫ kernel.map (restrictAb Y (cut O W))
    (restrictAb X (cut (pullOpen f O) (pullOpen f W)))
    (additiveSingularSectionsPullback f W) (additiveSingularSectionsPullback f (W ⊓ O))
    (additiveSingularSectionsPullback_restrict f (cut O W)) ≫
      (supportedAdditiveKernelIso X (pullOpen f O) (pullOpen f W)).inv

/-- Forgetting the support condition commutes with additive pullback. -/
theorem additiveSupportedSectionsPullback_inclusion {X Y : TopCat.{0}} (f : X ⟶ Y) (O W : Opens Y) :
    additiveSupportedSectionsPullback f O W ≫ sIncl X (pullOpen f O) (pullOpen f W) =
      sIncl Y O W ≫ additiveSingularSectionsPullback f W := by
  let a := supportedAdditiveKernelIso Y O W
  let b := supportedAdditiveKernelIso X (pullOpen f O) (pullOpen f W)
  let r := restrictAb Y (cut O W)
  let s := restrictAb X (cut (pullOpen f O) (pullOpen f W))
  let u := additiveSingularSectionsPullback f W
  let j := kernel.map r s u (additiveSingularSectionsPullback f (W ⊓ O)) (additiveSingularSectionsPullback_restrict f (cut O W))
  have ha : a.hom ≫ kernel.ι r = sIncl Y O W := HomologicalComplex.Hom.ext
    (funext fun n => supportedDegreeKernelIso_ι Y O W n)
  have hb : b.hom ≫ kernel.ι s = sIncl X (pullOpen f O) (pullOpen f W) := HomologicalComplex.Hom.ext
    (funext fun n => supportedDegreeKernelIso_ι X (pullOpen f O) (pullOpen f W) n)
  have hj : j ≫ kernel.ι s = kernel.ι r ≫ u := kernel.lift_ι _ _ _
  change (a.hom ≫ j ≫ b.inv) ≫ sIncl X (pullOpen f O) (pullOpen f W) = _
  rw [← hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hj, reassoc_of% ha, u]

/-- Forgetting rational coefficients identifies both actual supported cochain
pullbacks, with the same inverse image of the open complement. -/
theorem supportedSingularSectionCochainForgetIso_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (O W : Opens Y) :
    QA.map (supportedSectionsPullback Q f O W) ≫ (supportedSingularSectionCochainForgetIso X (pullOpen f O) (pullOpen f W)).hom =
      (supportedSingularSectionCochainForgetIso Y O W).hom ≫ additiveSupportedSectionsPullback f O W := by
  let i := sIncl X (pullOpen f O) (pullOpen f W)
  let b := supportedAdditiveKernelIso X (pullOpen f O) (pullOpen f W)
  let r := restrictAb X (cut (pullOpen f O) (pullOpen f W))
  have hb : b.hom ≫ kernel.ι r = i := HomologicalComplex.Hom.ext
    (funext fun n => supportedDegreeKernelIso_ι X (pullOpen f O) (pullOpen f W) n)
  have : Mono i := hb ▸ inferInstance
  apply (cancel_mono i).1
  let q := supportedSectionsPullback Q f O W
  let a := (singularSectionCochainForgetIso X (pullOpen f W)).hom
  let u := supportedSingularSheafSectionsInclusion Q X (pullOpen f O) (pullOpen f W)
  let v := supportedSingularSheafSectionsInclusion Q Y O W
  let g := singularSheafSectionsPullback Q f W
  have hq : q ≫ u = v ≫ g := supportedSectionsPullback_inclusion Q f O W
  simp only [Category.assoc, i, supportedSingularSectionCochainForgetIso_inclusion,
    additiveSupportedSectionsPullback_inclusion, reassoc_of% supportedSingularSectionCochainForgetIso_inclusion]
  change QA.map q ≫ QA.map u ≫ a = QA.map v ≫ (singularSectionCochainForgetIso Y W).hom ≫ additiveSingularSectionsPullback f W
  rw [← QA.map_comp_assoc, hq, QA.map_comp_assoc, singularSectionCochainForgetIso_pullback]

/-- Restriction of actual additive supported singular sections between ambient opens. -/
def additiveSupportedSectionsRestriction (X : TopCat.{0}) (O : Opens X) {U W : Opens X} (i : U ⟶ W) :
    (Ev X W).obj (SAb X O) ⟶ (Ev X U).obj (SAb X O) :=
  SectionRestrictionCone.TopCat.Sheaf.sectionComplexRestriction X (.up ℕ) (SAb X O) i

private theorem additiveSupportedSectionsRestriction_inclusion (X : TopCat.{0}) (O : Opens X) {U W : Opens X}
    (i : U ⟶ W) : additiveSupportedSectionsRestriction X O i ≫ sIncl X O U = sIncl X O W ≫ restrictAb X i := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ((sheafSectionsSupportedOutsideInclusion X O).app ((SA X).X n)).hom.naturality i.op

/-- The supported coefficient comparison is compatible with neighborhood restriction. -/
theorem supportedSingularSectionCochainForgetIso_restrict (X : TopCat.{0}) (O : Opens X) {U W : Opens X}
    (i : U ⟶ W) :
    QA.map (supportedSingularSheafSectionsRestriction Q X O i) ≫ (supportedSingularSectionCochainForgetIso X O U).hom =
      (supportedSingularSectionCochainForgetIso X O W).hom ≫ additiveSupportedSectionsRestriction X O i := by
  let h := sIncl X O U
  let b := supportedAdditiveKernelIso X O U
  let r := restrictAb X (cut O U)
  have hb : b.hom ≫ kernel.ι r = h := HomologicalComplex.Hom.ext (funext fun n => supportedDegreeKernelIso_ι X O U n)
  have : Mono h := hb ▸ inferInstance
  apply (cancel_mono h).1
  let d := supportedSingularSheafSectionsRestriction Q X O i
  let p := supportedSingularSheafSectionsInclusion Q X O U
  let q := supportedSingularSheafSectionsInclusion Q X O W
  let a := (singularSectionCochainForgetIso X U).hom
  let b := (singularSectionCochainForgetIso X W).hom
  let u := OpenSheafComparison.singularSheafSectionsRestriction Q X i
  have h₀ : d ≫ p = q ≫ u := RelativeSupportedNaturality.supportedSingularSheafSectionsInclusion_naturality Q X O i
  simp only [h, Category.assoc, supportedSingularSectionCochainForgetIso_inclusion,
    additiveSupportedSectionsRestriction_inclusion, reassoc_of% supportedSingularSectionCochainForgetIso_inclusion]
  change QA.map d ≫ QA.map p ≫ a = QA.map q ≫ b ≫ restrictAb X i
  rw [← QA.map_comp_assoc, h₀, QA.map_comp_assoc, singularSectionCochainForgetIso_naturality]

#print axioms supportedSingularSectionCochainForgetIso
#print axioms supportedSingularSectionCochainForgetIso_inclusion
#print axioms supportedSingularSectionCochainForgetIso_pullback
#print axioms supportedSingularSectionCochainForgetIso_restrict

end

end MumfordUpstream.SupportedSingularCoefficientComparison
