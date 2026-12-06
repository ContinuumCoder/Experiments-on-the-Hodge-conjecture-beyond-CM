import MumfordUpstream.SingularSheafRationalComplex
import OAI.AlgebraicTopology.Cohomology.Singular.SupportedRelativeComparison
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSupportedNaturality
import OAI.AlgebraicTopology.Support.DerivedSectionsLocalization
import OAI.AlgebraicTopology.Support.FlasqueSections
import OAI.AlgebraicTopology.Support.SectionRestrictionCone

/-! The supported sheafification square preserves the ordinary
rational-to-complex map of relative cochains on each open. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.CycleClass.Geometric.SupportStalkVanishes.Cohomology
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.SectionRestrictionCone.TopCat.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev c := ComplexShape.up ℕ
private abbrev U (K : Type) [Field K] : ModuleCat.{0} K ⥤ Ab := forget₂ _ _
private abbrev F (K : Type) [Field K] := (U K).mapHomologicalComplex c
private abbrev E (X : TopCat.{0}) (W : Opens X) := (supportEvaluation X W).mapHomologicalComplex c
private abbrev P (K : Type) [Field K] (X : TopCat.{0}) := singularPresheafComplex (ModuleCat.of K K) X
private abbrev USh (K : Type) [Field K] (X : TopCat.{0}) := sheafCompose (Opens.grothendieckTopology X) (U K)
local instance (K : Type) [Field K] (X : TopCat.{0}) : (USh K X).Additive := ⟨by intros; rfl⟩

private abbrev S (K : Type) [Field K] (X : TopCat.{0}) := ((USh K X).mapHomologicalComplex c).obj
  (SheafQuasiIso.sheafifiedCochainComplex (P K X))

variable (X : TopCat.{0}) (O W : Opens X)

private abbrev V := RelativeOpenSupport.relativeOpenSubspace (O : Set X) W
private abbrev R (K : Type) [Field K] := relativeSingularCochains (ModuleCat.of K K) (TopCat.of W) (V X O W)
private abbrev σ := rationalToComplexSingularSheafMap X
private abbrev σ₀ := (F ℚ).map (rationalToComplexCochain (TopCat.of W))
private abbrev ρ := (F ℚ).map (rationalToComplexRelativeCochains (TopCat.of W) (V X O W))
private abbrev s (K : Type) [Field K] := OpenSheafComparison.singularCochainsToOpenSheafSections (ModuleCat.of K K) X W
private abbrev σW : (F ℚ).obj (OpenSheafComparison.singularSheafSections Q X W) ⟶
    (F ℂ).obj (OpenSheafComparison.singularSheafSections C X W) := (E X W).map (σ X)

/-- The additive square of ordinary and sheafified absolute cochains,
evaluated on genuine opens. -/
theorem absoluteSheafification_coefficient :
    (F ℚ).map (s X W ℚ) ≫ σW X W = σ₀ X W ≫ (F ℂ).map (s X W ℂ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  have h := congrArg (fun f => f.app (op W)) (rationalToComplexSingularSheafMap_unit X n)
  exact h

private abbrev k (K : Type) [Field K] := OpenSheafComparison.singularSheafSectionsRestriction (ModuleCat.of K K) X
  (homOfLE (inf_le_left : W ⊓ O ≤ W))
private abbrev ak (K : Type) [Field K] := (F K).map (k X O W K)
private abbrev T (K : Type) [Field K] := (F K).obj (kernel (k X O W K))
private abbrev u (K : Type) [Field K] := (F K).map (kernel.ι (k X O W K))
private abbrev i (K : Type) [Field K] := (F K).map (relativeCochainInclusion (ModuleCat.of K K) (TopCat.of W) (V X O W))

private theorem sectionRestriction_coefficient :
    ak X O W ℚ ≫ σW X (W ⊓ O) = σW X W ≫ ak X O W ℂ := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ((σ X).f n).hom.naturality (homOfLE (inf_le_left : W ⊓ O ≤ W)).op

/-- Coefficients act on the actual sheafified section restriction kernel. -/
def supportedSectionCoefficient : T X O W ℚ ⟶ T X O W ℂ :=
  (PreservesKernel.iso (F ℚ) (k X O W ℚ)).hom ≫
    kernel.map (ak X O W ℚ) (ak X O W ℂ) (σW X W) (σW X (W ⊓ O))
      (sectionRestriction_coefficient X O W) ≫
    (PreservesKernel.iso (F ℂ) (k X O W ℂ)).inv

theorem supportedSectionCoefficient_inclusion :
    supportedSectionCoefficient X O W ≫ u X O W ℂ = u X O W ℚ ≫ σW X W := by
  rw [supportedSectionCoefficient,Category.assoc,Category.assoc,PreservesKernel.iso_inv_ι,
    kernel.lift_ι,← Category.assoc]
  exact congrArg (· ≫ σW X W) (kernelComparison_comp_ι (k X O W ℚ) (F ℚ))

private def relativeToSupported (K : Type) [Field K] : (F K).obj (R X O W K) ⟶ T X O W K :=
  (F K).map ((RelativeOpenSupport.relativeOpenSupportKernelIso X (ModuleCat.of K K) O W).hom ≫
    SupportedRelativeMap.openSupportedSingularKernelComparison (ModuleCat.of K K) X O W)

private theorem relativeToSupported_inclusion (K : Type) [Field K] :
    relativeToSupported X O W K ≫ u X O W K = i X O W K ≫ (F K).map (s X W K) := by
  rw [relativeToSupported,← (F K).map_comp,← (F K).map_comp,Category.assoc,
    SupportedRelativeMap.openSupportedSingularKernelComparison_inclusion,
    ← Category.assoc,RelativeOpenSupport.relativeOpenSupportKernelIso_inclusion]

/-- The same relative cochain maps give the coefficient change before
sheafifying and on supported sheaf sections. -/
theorem relativeSheafification_coefficient :
    relativeToSupported X O W ℚ ≫ supportedSectionCoefficient X O W =
      ρ X O W ≫ relativeToSupported X O W ℂ := by
  let : Mono (u X O W ℂ) := Functor.map_mono _ _
  apply (cancel_mono (u X O W ℂ)).mp
  simp only [Category.assoc,supportedSectionCoefficient_inclusion,relativeToSupported_inclusion,
    reassoc_of% relativeToSupported_inclusion,absoluteSheafification_coefficient]
  have h : ρ X O W ≫ i X O W ℂ = i X O W ℚ ≫ σ₀ X W := by
    rw [← (F ℚ).map_comp]
    exact (congrArg (F ℚ).map (rationalToComplexRelativeCochains_inclusion (TopCat.of W) (V X O W))).trans
      ((F ℚ).map_comp _ _)
  rw [← Category.assoc (ρ X O W),h,Category.assoc]

private abbrev L := sheafSectionsSupportedOutside X O
local instance supportAdditive : (L X O).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp [L,sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]

private abbrev Y (K : Type) [Field K] := ((L X O).mapHomologicalComplex c).obj (S K X)

/-- The additive realization of the supported singular sheaf complex. -/
abbrev additiveSingularSupport (K : Type) [Field K] := Y X O K

/-- The coefficient map on the supported singular sheaf complex. -/
abbrev additiveSingularSupportCoefficient : Y X O ℚ ⟶ Y X O ℂ :=
  ((L X O).mapHomologicalComplex c).map (σ X)
private abbrev l (K : Type) [Field K] :=
  ((sheafSectionsSupportedOutsideInclusion X O).mapHomologicalComplex c).app (S K X)

private def supportedAdditiveDegreeIso (K : Type) [Field K] (n : ℕ) :
    ((E X W).obj (Y X O K)).X n ≅ (kernel (ak X O W K)).X n := by
  let A := (S K X).X n
  let e := supportedOutsideIntersectionIso X O W A
  exact DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso X O W A ≪≫
    (kernelCompMono _ e.hom).symm ≪≫
    kernelIsoOfEq (FlasqueSections.TopCat.Sheaf.toOpenRestrictionPushforward_intersection X O W A) ≪≫
    (PreservesKernel.iso (HomologicalComplex.eval Ab c n) (ak X O W K)).symm

private theorem supportedAdditiveDegreeIso_inclusion (K : Type) [Field K] (n : ℕ) :
    (supportedAdditiveDegreeIso X O W K n).hom ≫ (kernel.ι (ak X O W K)).f n =
      ((E X W).map (l X O K)).f n := by
  let j := PreservesKernel.iso (HomologicalComplex.eval Ab c n) (ak X O W K)
  have h : j.hom ≫ kernel.ι ((ak X O W K).f n) = (kernel.ι (ak X O W K)).f n := kernelComparison_comp_ι _ _
  rw [← h]
  simp only [supportedAdditiveDegreeIso,Iso.trans_hom,Category.assoc,Iso.symm_hom,j,Iso.inv_hom_id_assoc]
  simp [kernelCompMono,DerivedSectionsOn.TopCat.Sheaf.sheafSectionsSupportedOutsideOnOpenIso]
  let A := (S K X).X n
  let r := A.obj.map (homOfLE (inf_le_left : W ⊓ O ≤ W)).op
  let q := (toOpenRestrictionPushforward X O).app A
  let J := supportEvaluation X W
  change kernelComparison q J ≫ kernel.lift r (kernel.ι (J.map q)) _ ≫ kernel.ι r = J.map (kernel.ι q)
  rw [kernel.lift_ι]
  exact kernelComparison_comp_ι q J

private def supportedAdditiveIso (K : Type) [Field K] :
    (E X W).obj (Y X O K) ≅ kernel (ak X O W K) :=
  HomologicalComplex.Hom.isoOfComponents (supportedAdditiveDegreeIso X O W K) (by
    intro i j _
    let v := kernel.ι (ak X O W K)
    let e := supportedAdditiveDegreeIso X O W K
    apply (cancel_mono (v.f j)).mp
    change (e i).hom ≫ _ ≫ v.f j = _ ≫ (e j).hom ≫ v.f j
    rw [← v.comm,← Category.assoc,supportedAdditiveDegreeIso_inclusion,supportedAdditiveDegreeIso_inclusion]
    exact ((E X W).map (l X O K)).comm i j)

/-- The section comparison lands in the support functor applied to the
same additive singular sheaf complex. -/
def relativeToAdditiveSupport (K : Type) [Field K] : (F K).obj (R X O W K) ⟶ (E X W).obj (Y X O K) :=
  relativeToSupported X O W K ≫ (PreservesKernel.iso (F K) (k X O W K)).hom ≫ (supportedAdditiveIso X O W K).inv

private theorem supportedAdditiveIso_inclusion (K : Type) [Field K] :
    (supportedAdditiveIso X O W K).hom ≫ kernel.ι (ak X O W K) = (E X W).map (l X O K) :=
  HomologicalComplex.Hom.ext (funext fun n => supportedAdditiveDegreeIso_inclusion X O W K n)

theorem relativeToAdditiveSupport_inclusion (K : Type) [Field K] :
    relativeToAdditiveSupport X O W K ≫ (E X W).map (l X O K) = i X O W K ≫ (F K).map (s X W K) := by
  rw [← supportedAdditiveIso_inclusion,relativeToAdditiveSupport,Category.assoc,Category.assoc,
    Iso.inv_hom_id_assoc]
  have h := kernelComparison_comp_ι (k X O W K) (F K)
  change (PreservesKernel.iso (F K) (k X O W K)).hom ≫ kernel.ι (ak X O W K) = u X O W K at h
  rw [h,relativeToSupported_inclusion]

private abbrev Frel (K : Type) [Field K] :=
  RelativeOpenSupport.relativeCochainPresheaf (ModuleCat.of K K) X (O : Set X) ⋙ F K

private abbrev restr {A B : Opens X} (j : A ⟶ B) := (supportEvaluationRestriction X j).mapHomologicalComplex c

/-- The relative sheafification square also commutes with restriction of
the actual ambient neighborhood. -/
theorem relativeToAdditiveSupport_restrict (K : Type) [Field K]
    {W₀ W₁ : Opens X} (j : W₀ ⟶ W₁) :
    (Frel X O K).map j.op ≫ relativeToAdditiveSupport X O W₀ K =
      relativeToAdditiveSupport X O W₁ K ≫ (restr X j).app (Y X O K) := by
  let a := (E X W₀).map (l X O K)
  let u₀ := relativeToAdditiveSupport X O W₀ K
  let u₁ := relativeToAdditiveSupport X O W₁ K
  let r : (F K).obj (R X O W₁ K) ⟶ (F K).obj (R X O W₀ K) := (Frel X O K).map j.op
  have ha : (supportedAdditiveIso X O W₀ K).hom ≫ kernel.ι (ak X O W₀ K) = a :=
    supportedAdditiveIso_inclusion X O W₀ K
  let : Mono a := ha ▸ inferInstanceAs (Mono ((supportedAdditiveIso X O W₀ K).hom ≫ kernel.ι (ak X O W₀ K)))
  apply (cancel_mono a).mp
  have hn : (restr X j).app (Y X O K) ≫ a = (E X W₁).map (l X O K) ≫ (restr X j).app (S K X) :=
    ((restr X j).naturality (l X O K)).symm
  let p := (Opens.toTopCat X).map j
  let k := ModuleCat.of K K
  let p' := Functor.singularPullback k p
  let z := OpenSheafComparison.singularSheafSectionsRestriction k X j
  have hr : r ≫ i X O W₀ K = i X O W₁ K ≫ (F K).map p' := by
    change (F K).map (relativeSingularCochainsMap k p (fun _ hx => hx)) ≫ (F K).map _ = (F K).map _ ≫ (F K).map p'
    rw [← (F K).map_comp,← (F K).map_comp]
    exact congrArg (F K).map (relativeCochainInclusion_naturality k p (fun _ hx => hx))
  have hs : (F K).map p' ≫ (F K).map (s X W₀ K) = (F K).map (s X W₁ K) ≫ (restr X j).app (S K X) := by
    change (F K).map p' ≫ (F K).map (s X W₀ K) = (F K).map (s X W₁ K) ≫ (F K).map z
    rw [← (F K).map_comp,← (F K).map_comp]
    exact congrArg (F K).map (OpenSheafComparison.singularCochainsToOpenSheafSections_naturality k X j)
  change (r ≫ u₀) ≫ a = (u₁ ≫ _) ≫ a
  rw [Category.assoc,relativeToAdditiveSupport_inclusion,Category.assoc,hn]
  rw [← Category.assoc r,hr,Category.assoc,hs,← Category.assoc,← relativeToAdditiveSupport_inclusion,Category.assoc]

theorem relativeToAdditiveSupport_quasiIso (K : Type) [Field K] [CharZero K] [MetrizableSpace X] :
    QuasiIso (relativeToAdditiveSupport X O W K) := by
  let M := ModuleCat.of K K
  let g := SupportedRelativeMap.relativeToSupportedSheafSections M X O W
  let b := supportedSingularSheafSectionsIsoKernel M X O W
  let j := kernel.ι (k X O W K)
  let : QuasiIso g := SupportedRelativeComparison.quasiIso_relativeToSupportedSheafSections_of_metrizable K X O W
  have hb : b.hom ≫ j = supportedSingularSheafSectionsInclusion M X O W :=
    supportedSingularSheafSectionsIsoKernel_inclusion M X O W
  have he : g ≫ b.hom = (RelativeOpenSupport.relativeOpenSupportKernelIso X M O W).hom ≫
        SupportedRelativeMap.openSupportedSingularKernelComparison M X O W := by
    apply (cancel_mono j).mp
    rw [Category.assoc,hb,SupportedRelativeMap.relativeToSupportedSheafSections_inclusion,
      Category.assoc,SupportedRelativeMap.openSupportedSingularKernelComparison_inclusion,
      ← Category.assoc,RelativeOpenSupport.relativeOpenSupportKernelIso_inclusion]
  change QuasiIso ((F K).map (_ ≫ _) ≫ (PreservesKernel.iso _ _).hom ≫ (supportedAdditiveIso X O W K).inv)
  rw [← he]
  infer_instance

/-- On supported additive sheaves the map still changes the coefficients
of the original relative cochains. -/
theorem additiveSupport_coefficient :
    relativeToAdditiveSupport X O W ℚ ≫ (E X W).map (additiveSingularSupportCoefficient X O) =
      ρ X O W ≫ relativeToAdditiveSupport X O W ℂ := by
  let T := (E X W).map (l X O ℂ)
  have hT : (supportedAdditiveIso X O W ℂ).hom ≫ kernel.ι (ak X O W ℂ) = T := supportedAdditiveIso_inclusion X O W ℂ
  let : Mono T := hT ▸ inferInstanceAs (Mono ((supportedAdditiveIso X O W ℂ).hom ≫ kernel.ι (ak X O W ℂ)))
  apply (cancel_mono T).mp
  have h : (E X W).map (((L X O).mapHomologicalComplex c).map (σ X)) ≫ T =
      (E X W).map (l X O ℚ) ≫ σW X W := by
    rw [← (E X W).map_comp,← (E X W).map_comp]
    exact congrArg (E X W).map (((sheafSectionsSupportedOutsideInclusion X O).mapHomologicalComplex c).naturality (σ X))
  have hρ : ρ X O W ≫ i X O W ℂ = i X O W ℚ ≫ σ₀ X W := by
    rw [← (F ℚ).map_comp]
    exact (congrArg (F ℚ).map (rationalToComplexRelativeCochains_inclusion (TopCat.of W) (V X O W))).trans
      ((F ℚ).map_comp _ _)
  calc
    _ = (relativeToAdditiveSupport X O W ℚ ≫ (E X W).map (l X O ℚ)) ≫ σW X W := by
      rw [Category.assoc,h,Category.assoc]
    _ = i X O W ℚ ≫ (σ₀ X W ≫ (F ℂ).map (s X W ℂ)) := by
      rw [relativeToAdditiveSupport_inclusion,Category.assoc,absoluteSheafification_coefficient]
    _ = _ := by
      rw [Category.assoc,relativeToAdditiveSupport_inclusion,← Category.assoc (ρ X O W),hρ,Category.assoc]

theorem additiveSingularSupport_flasque (K : Type) [Field K] [MetrizableSpace X] (n : ℕ) :
    ((additiveSingularSupport X O K).X n).IsFlasque := by
  let A := (SheafQuasiIso.sheafifiedCochainComplex (P K X)).X n
  let B : X.Sheaf Ab := (USh K X).obj A
  have hA : A.IsFlasque := SheafFlasque.sheafifiedSingularCochains_isFlasque_of_metrizable (ModuleCat.of K K) X n
  have hB : B.IsFlasque := ⟨fun f => by
    let : Epi (A.presheaf.map f) := hA.epi f
    change Epi ((U K).map (A.presheaf.map f))
    infer_instance⟩
  let : B.IsFlasque := hB
  exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X O B

#print axioms absoluteSheafification_coefficient
#print axioms relativeSheafification_coefficient
#print axioms relativeToAdditiveSupport_quasiIso
#print axioms relativeToAdditiveSupport_restrict
#print axioms additiveSupport_coefficient
#print axioms additiveSingularSupport_flasque

end
end MumfordUpstream.RelativeSheafRationalComplex
