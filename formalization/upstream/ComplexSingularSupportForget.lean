import OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget
import OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes
import OAI.AlgebraicTopology.Support.FlasqueSections
import OAI.AlgebraicTopology.Support.DerivedSectionsLocalization
import OAI.Algebra.Homology.MapExtend

/-! The complex-linear and additive supported cochain complexes have the
same actual restriction kernels. -/

namespace MumfordUpstream.ComplexSingularSupportForget

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Support
open DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev C := ModuleCat.{0} ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (X : TopCat.{0}) := X.Sheaf C
private abbrev As (X : TopCat.{0}) := X.Sheaf Ab
private abbrev G := sheafForget
private abbrev Gc (X : TopCat.{0}) := (G X).mapHomologicalComplex (.up ℕ)

variable {X : TopCat.{0}} (U : Opens X)

private def restrictionForgetIso (F : Sh X) :
    (G X).obj ((SheafClosedSupport.Cohomology.openRestrictionPushforwardFunctor U).obj F) ≅
      (openRestrictionPushforward X U).obj ((G X).obj F) :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) Ab).preimageIso
    (NatIso.ofComponents (fun V => (supportedOutsideIntersectionIso X U V.unop ((G X).obj F)).symm)
      (by intro V W k
          change ((G X).obj F).obj.map _ ≫ ((G X).obj F).obj.map _ =
            ((G X).obj F).obj.map _ ≫ ((G X).obj F).obj.map _
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1))

private theorem restrictionForgetIso_comm (F : Sh X) :
    (G X).map (SheafClosedSupport.Cohomology.sheafRestrictionToOpen U F) ≫
      (restrictionForgetIso U F).hom =
    (toOpenRestrictionPushforward X U).app ((G X).obj F) := by
  apply (TopCat.Sheaf.forget Ab X).map_injective
  apply NatTrans.ext
  funext V
  rw [Functor.map_comp, NatTrans.comp_app]
  let H := (G X).obj F
  let e := supportedOutsideIntersectionIso X U V.unop H
  have hE : ((TopCat.Sheaf.forget Ab X).map (restrictionForgetIso U F).hom).app V = e.inv := rfl
  rw [hE]
  change H.obj.map (homOfLE (inf_le_left : V.unop ⊓ U ≤ V.unop)).op ≫ e.inv =
    ((toOpenRestrictionPushforward X U).app H).hom.app V
  exact (Iso.comp_inv_eq e).mpr
    (FlasqueSections.TopCat.Sheaf.toOpenRestrictionPushforward_intersection X U V.unop H).symm

private def supportedForgetTermIso (F : Sh X) :
    (G X).obj (SheafClosedSupport.Cohomology.closedSupportSheaf U F) ≅
      (sheafSectionsSupportedOutside X U).obj ((G X).obj F) :=
  PreservesKernel.iso (G X) (SheafClosedSupport.Cohomology.sheafRestrictionToOpen U F) ≪≫
    kernel.mapIso _ _ (Iso.refl _) (restrictionForgetIso U F)
      ((restrictionForgetIso_comm U F).trans (Category.id_comp _).symm)

private theorem supportedForgetTermIso_inclusion (F : Sh X) :
    (supportedForgetTermIso U F).hom ≫
        (sheafSectionsSupportedOutsideInclusion X U).app ((G X).obj F) =
      (G X).map (SheafClosedSupport.Cohomology.closedSupportSheafInclusion U F) := by
  change (supportedForgetTermIso U F).hom ≫ kernel.ι _ = (G X).map (kernel.ι _)
  simp only [supportedForgetTermIso, Iso.trans_hom, Category.assoc, kernel.mapIso_hom,
    kernel.map, kernel.lift_ι, Iso.refl_hom, Category.comp_id]
  exact kernelComparison_comp_ι _ _

variable (K : CochainComplex (Sh X) ℕ)

private def supportedForgetDegreeIso (n : ℕ) :
    ((Gc X).obj (SupportStalkVanishes.Cohomology.supportedSheafComplex U K)).X n ≅
      (((sheafSectionsSupportedOutside X U).mapHomologicalComplex (.up ℕ)).obj ((Gc X).obj K)).X n :=
  (G X).mapIso (SupportStalkVanishes.Cohomology.supportedSheafComplexDegreeIso U K n) ≪≫
    supportedForgetTermIso U (K.X n)

private theorem supportedForgetDegreeIso_inclusion (n : ℕ) :
    (supportedForgetDegreeIso U K n).hom ≫
        (sheafSectionsSupportedOutsideInclusion X U).app ((G X).obj (K.X n)) =
      (G X).map ((SupportStalkVanishes.Cohomology.supportedSheafComplexInclusion U K).f n) := by
  rw [supportedForgetDegreeIso, Iso.trans_hom, Category.assoc,
    supportedForgetTermIso_inclusion, Functor.mapIso_hom, ← Functor.map_comp,
    SupportStalkVanishes.Cohomology.supportedSheafComplexDegreeIso_inclusion]

def supportedForgetCochainIso :
    (Gc X).obj (SupportStalkVanishes.Cohomology.supportedSheafComplex U K) ≅
      ((sheafSectionsSupportedOutside X U).mapHomologicalComplex (.up ℕ)).obj ((Gc X).obj K) := by
  refine HomologicalComplex.Hom.isoOfComponents (supportedForgetDegreeIso U K) ?_
  intro i j hij
  let F := sheafSectionsSupportedOutside X U
  let a := (sheafSectionsSupportedOutsideInclusion X U)
  let b := SupportStalkVanishes.Cohomology.supportedSheafComplexInclusion U K
  let e := supportedForgetDegreeIso U K
  apply (cancel_mono (a.app ((G X).obj (K.X j)))).mp
  change (e i).hom ≫ F.map ((G X).map (K.d i j)) ≫ a.app ((G X).obj (K.X j)) =
    (G X).map ((SupportStalkVanishes.Cohomology.supportedSheafComplex U K).d i j) ≫
      (e j).hom ≫ a.app ((G X).obj (K.X j))
  have hi : (e i).hom ≫ a.app ((G X).obj (K.X i)) = (G X).map (b.f i) :=
    supportedForgetDegreeIso_inclusion U K i
  have hj : (e j).hom ≫ a.app ((G X).obj (K.X j)) = (G X).map (b.f j) :=
    supportedForgetDegreeIso_inclusion U K j
  have hn : F.map ((G X).map (K.d i j)) ≫ a.app ((G X).obj (K.X j)) =
    a.app ((G X).obj (K.X i)) ≫ (G X).map (K.d i j) := a.naturality _
  rw [hn, ← Category.assoc, hi, hj, ← Functor.map_comp, ← Functor.map_comp, b.comm]

theorem supportedForgetCochainIso_inclusion :
    (supportedForgetCochainIso U K).hom ≫
        ((sheafSectionsSupportedOutsideInclusion X U).mapHomologicalComplex (.up ℕ)).app
          ((Gc X).obj K) =
      (Gc X).map (SupportStalkVanishes.Cohomology.supportedSheafComplexInclusion U K) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact supportedForgetDegreeIso_inclusion U K n

#print axioms supportedForgetCochainIso_inclusion

#print axioms supportedForgetCochainIso

end
end MumfordUpstream.ComplexSingularSupportForget
