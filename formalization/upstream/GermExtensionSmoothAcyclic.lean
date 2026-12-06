import MumfordUpstream.GermExtensionByZero
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.GodementGlobalExactness
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.FormExtVanishing

/-! Smooth forms whose germs vanish on the closed complement are
globally acyclic on the compact ambient manifold. Smooth partitions of
unity act on the subsheaf and lift the actual Godement cocycles. -/

namespace Mumford.GermExtensionSmoothAcyclic

open OAI CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Set
open CategoryTheory.Abelian
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Godement
open OAI.Analysis.DifferentialForms.Manifold
open Mumford.GermExtensionByZero
open scoped _root_.Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {X : TopCat.{0}} (Z : Set X)

theorem extensionMap_vanishesOn {F G : Sheaves (X := X)} (a : F ⟶ G) (V : Opens X)
    (ha : Locality.VanishesOn a V) :
    Locality.VanishesOn ((extensionFunctor Z).map a) V := by
  intro W hWV
  let ι := (extensionInclusion Z).app G
  have hmono : Mono ι := inferInstanceAs (Mono (kernel.ι ((boundaryGerms Z).app G)))
  have hp : Mono ι.hom := (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono _ _ _).1 hmono
  have : Mono (ι.hom.app (op W)) := (NatTrans.mono_iff_mono_app _).1 hp _
  apply (cancel_mono (ι.hom.app (op W))).1
  have he := congrArg (fun f => f.hom.app (op W)) ((extensionInclusion Z).naturality a)
  change ((extensionFunctor Z).map a).hom.app (op W) ≫ ι.hom.app (op W) =
    ((extensionInclusion Z).app F).hom.app (op W) ≫ a.hom.app (op W) at he
  rw [he, ha W hWV, comp_zero, zero_comp]

private theorem extension_partition {ι : Type} [Fintype ι] {F : Sheaves (X := X)}
    (b : ι → (F ⟶ F)) (V : ι → Opens X)
    (hb : ∀ i, Locality.VanishesOn (b i) (V i)) (hsum : ∑ i, b i = 𝟙 F) :
    (∀ i, Locality.VanishesOn ((extensionFunctor Z).map (b i)) (V i)) ∧
      ∑ i, (extensionFunctor Z).map (b i) = 𝟙 ((extensionFunctor Z).obj F) := by
  exact ⟨fun i => extensionMap_vanishesOn Z (b i) (V i) (hb i), by
    rw [← CategoryTheory.Functor.map_sum, hsum, CategoryTheory.Functor.map_id]⟩

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (D : Set M)

def forms (p : ℕ) :=
  (extensionFunctor (X := TopCat.of M) D).obj (ManifoldSheaf.manifoldFormSheaf E M p)

private theorem finite_partition_global_lift {T : TopCat.{0}} [CompactSpace T]
    (F : T.Sheaf (ModuleCat ℂ))
    (hPartition : ∀ {ι : Type} [Fintype ι] (U : ι → Opens T), (∀ x : T, ∃ i, x ∈ U i) →
      ∃ (V : ι → Opens T) (b : ι → (F ⟶ F)), (∀ i, U i ⊔ V i = ⊤) ∧
        (∀ i, Locality.VanishesOn (b i) (V i)) ∧ ∑ i, b i = 𝟙 F)
    (n : ℕ) (z : ((Resolution.godementComplex T F).X (n + 1)).obj.obj (op ⊤))
    (hz : ((Resolution.godementComplex T F).d
      (n + 1) (n + 2)).hom.app (op ⊤) z = 0) :
    ∃ t : ((Resolution.godementComplex T F).X n).obj.obj (op ⊤),
      ((Resolution.godementComplex T F).d n (n + 1)).hom.app (op ⊤) t = z := by
  classical
  let K := Resolution.godementComplex T F
  let S := K.sc' n (n + 1) (n + 2)
  have hS : S.Exact := (K.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).mp
    (Resolution.godementComplex_exactAt_succ T F n)
  have hlocal (x : T) : ∃ U : Opens T, x ∈ U ∧
      ∃ a : (K.X n).obj.obj (op U), (K.d n (n + 1)).hom.app (op U) a =
        (K.X (n + 1)).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op z := by
    obtain ⟨U,_,hxU,a,ha⟩ := Sheaf.ExactLocalLift.Godement.local_section_lift_of_exact S hS ⊤ z hz ⟨x,trivial⟩
    exact ⟨U,hxU,a,ha⟩
  choose U hx a ha using hlocal
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set T))
    (fun x => (U x).isOpen) (by intro x _; exact mem_iUnion.mpr ⟨x,hx x⟩)
  have hcover : ∀ x : T, ∃ i : s, x ∈ U i.val := by
    intro x
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨V,b,hc,hb,hsum⟩ := hPartition (fun i : s => U i.val) hcover
  exact LocalSumIdentity.godement_finite_partition_lift (F := F) (fun i : s => U i.val) V hc
    b hb hsum n z (fun i => a i.val) (fun i => ha i.val)

theorem global_lift (p n : ℕ)
    (z : ((Resolution.godementComplex (TopCat.of M) (forms E M D p)).X (n + 1)).obj.obj (op ⊤))
    (hz : ((Resolution.godementComplex (TopCat.of M) (forms E M D p)).d
      (n + 1) (n + 2)).hom.app (op ⊤) z = 0) :
    ∃ t : ((Resolution.godementComplex (TopCat.of M) (forms E M D p)).X n).obj.obj (op ⊤),
      ((Resolution.godementComplex (TopCat.of M) (forms E M D p)).d n (n + 1)).hom.app (op ⊤) t = z := by
  classical
  apply finite_partition_global_lift (forms E M D p) ?_ n z hz
  intro ι hι U hcover
  obtain ⟨V,b,hc,hb,hsum⟩ := Smooth.SheafPartition.Godement.exists_smoothFormSheaf_partition
    E M U hcover p
  obtain ⟨hV,hId⟩ := extension_partition (X := TopCat.of M) D b V hb hsum
  refine ⟨V,fun i => (extensionFunctor (X := TopCat.of M) D).map (b i),hc,?_⟩
  exact ⟨hV,hId⟩

local instance : HasExt.{1} (ConstantSheafSections.ComplexSheaves (TopCat.of M)) :=
  HasExt.standard _

private theorem godement_sections_exactAt_succ (p n : ℕ) :
    (((FlasqueBiproduct.sections (⊤ : Opens M)).mapHomologicalComplex (.up ℕ)).obj
      (Resolution.godementComplex (TopCat.of M) (forms E M D p))).ExactAt (n + 1) := by
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).2
  rw [ShortComplex.moduleCat_exact_iff]
  exact global_lift E M D p n

private theorem injective_sections_exactAt_succ (p n : ℕ) :
    (((FlasqueBiproduct.sections (⊤ : Opens M)).mapHomologicalComplex (.up ℕ)).obj
      (injectiveResolution (forms E M D p)).cocomplex).ExactAt (n + 1) := by
  let F := forms E M D p
  have hq := Godement.Injective.godementToInjective_sections_quasiIso F ⊤
  let f := ((FlasqueBiproduct.sections (⊤ : Opens M)).mapHomologicalComplex (.up ℕ)).map
    (Godement.Injective.godementToInjective F)
  have hf : QuasiIso f := hq
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
  exact ((godement_sections_exactAt_succ E M D p n).isZero_homology).of_iso
    (isoOfQuasiIsoAt f (n + 1)).symm

/-- Each supported smooth form sheaf is acyclic for global sections. -/
theorem forms_ext_vanish (p q : ℕ) :
    Subsingleton (Ext.{1} (ConstantSheafSections.standardConstantSheaf (TopCat.of M))
      (forms E M D p) (q + 1)) := by
  let F := forms E M D p
  let I : InjectiveResolution (show ConstantSheafSections.ComplexSheaves (TopCat.of M) from F) :=
    injectiveResolution F
  have h := (injective_sections_exactAt_succ E M D p q).of_iso
    (ConstantSheafSections.constantHomSectionsComplexIso I.cocomplex).symm
  have hz : IsZero ((InjectiveHomologyExt.homSectionsComplex
      (C := ConstantSheafSections.ComplexSheaves (TopCat.of M)) (R := ℂ) I
      (ConstantSheafSections.standardConstantSheaf (TopCat.of M))).homology (q + 1)) :=
    h.isZero_homology
  have : Subsingleton ((InjectiveHomologyExt.homSectionsComplex
      (C := ConstantSheafSections.ComplexSheaves (TopCat.of M)) (R := ℂ) I
      (ConstantSheafSections.standardConstantSheaf (TopCat.of M))).homology (q + 1)) :=
    ModuleCat.subsingleton_of_isZero hz
  exact (InjectiveHomologyExt.homologyExtLinearEquiv
      (C := ConstantSheafSections.ComplexSheaves (TopCat.of M)) (R := ℂ)
      (X := ConstantSheafSections.standardConstantSheaf (TopCat.of M)) I
      (q + 1)).symm.injective.subsingleton

#print axioms global_lift
#print axioms forms_ext_vanish

end
end Mumford.GermExtensionSmoothAcyclic
