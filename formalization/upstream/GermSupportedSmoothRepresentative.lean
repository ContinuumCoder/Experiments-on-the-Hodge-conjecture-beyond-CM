import MumfordUpstream.ClosedConstantCohomologyLift
import MumfordUpstream.GermExtensionSmoothAcyclic
import MumfordUpstream.GermSupportedDeRhamResolution
import MumfordUpstream.GermResolvedCocycles

/-! A cohomology class in the kernel of restriction to a closed subset of
a compact smooth manifold has an ordinary closed smooth representative
that vanishes on an open neighborhood of the closed subset. -/

namespace Mumford.GermSupportedSmoothRepresentative

open OAI CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Topology TopologicalSpace Opposite
open OAI.Analysis.DifferentialForms.Manifold Algebra
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open Mumford.GermExtensionByZero Mumford.GermSupportedDeRhamResolution
open Mumford.GermResolvedCocycles
open scoped _root_.Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local instance supportedHasDerived : HasDerivedCategory.{1} (ComplexSheaves (TopCat.of M)) :=
  HasDerivedCategory.standard _
local instance supportedHasExt : HasExt.{1} (ComplexSheaves (TopCat.of M)) := HasExt.standard _

abbrev Form (n : ℕ) := SmoothManifoldForm E M n

private abbrev formSheaf (n : ℕ) := ManifoldSheaf.manifoldFormSheaf E M n

def formCocycle (n : ℕ) (β : Form E M n) :
    standardConstantSheaf (TopCat.of M) ⟶ (ambient E M).complex.X n :=
  (constantHomSectionsLinearEquiv (formSheaf E M n)).symm (SmoothManifoldForm.onOpen ⊤ β)

theorem formCocycle_closed_iff (n : ℕ) (β : Form E M n) :
    formCocycle E M n β ≫ (ambient E M).complex.d n (n + 1) = 0 ↔
      SmoothManifoldForm.d β = 0 := by
  rw [← (constantHomSectionsLinearEquiv (formSheaf E M (n + 1))).injective.eq_iff]
  rw [constantHomSectionsLinearEquiv_naturality,
    (constantHomSectionsLinearEquiv (formSheaf E M (n + 1))).map_zero]
  unfold formCocycle
  erw [LinearEquiv.apply_symm_apply]
  change (((SheafDeRham.manifoldDeRhamSheafComplex E M).d n (n + 1)).hom.app (op ⊤))
    (SmoothManifoldForm.onOpen ⊤ β) = 0 ↔ _
  rw [SheafDeRham.manifoldDeRhamSheafComplex_d]
  change Open.SmoothOpenManifoldForm.d (SmoothManifoldForm.onOpen ⊤ β) = 0 ↔ _
  rw [SmoothManifoldForm.onOpen_d]
  let eqv := SmoothManifoldForm.onTopEquiv (E := E) (M := M) (n := n + 1)
  change eqv (SmoothManifoldForm.d β) = 0 ↔ _
  rw [← eqv.map_zero, eqv.injective.eq_iff]

def formExt (n : ℕ) (β : Form E M n) (hβ : SmoothManifoldForm.d β = 0) :
    Ext.{1} (standardConstantSheaf (TopCat.of M)) (locallyConstantSheaf (TopCat.of M)) n :=
  @cocycleExt.{1,0,1} (ComplexSheaves (TopCat.of M)) _ _ _ (supportedHasExt (M := M)) _ _
    (ambient E M) n (formCocycle E M n β) ((formCocycle_closed_iff E M n β).2 hβ)

variable [CompactSpace M] [T2Space M] (D : Set M)

private abbrev coeff := locallyConstantSheaf (TopCat.of M)
private abbrev global := standardConstantSheaf (TopCat.of M)
private abbrev J := extensionFunctor (X := TopCat.of M) D

private theorem exists_lifted_cocycle (hD : IsClosed D) (n : ℕ)
    (a : Ext.{1} (global M) (coeff M) n)
    (ha : a.comp (Ext.mk₀ (Mumford.ClosedConstantExtension.restriction
      (X := TopCat.of M) D)) (add_zero n) = 0) :
    ∃ (z : global M ⟶ (supported E M D hD).complex.X n)
      (hz : z ≫ (supported E M D hD).complex.d n (n + 1) = 0),
      (cocycleExt.{1,0,1} (C := ComplexSheaves (TopCat.of M)) (supported E M D hD) n z hz).comp
        (Ext.mk₀ ((extensionInclusion (X := TopCat.of M) D).app (coeff M))) (add_zero n) = a := by
  obtain ⟨b,hb⟩ := ClosedConstantCohomologyLift.exists_germSupported_lift (X := TopCat.of M) D hD n a ha
  have hacyc (p q : ℕ) : Subsingleton (Ext.{1} (global M) ((J M D).obj (formSheaf E M p)) (q + 1)) :=
    GermExtensionSmoothAcyclic.forms_ext_vanish E M D p q
  obtain ⟨z,hz,hzb⟩ := exists_cocycleExt.{1,0,1} (C := ComplexSheaves (TopCat.of M))
    (supported E M D hD) ℂ hacyc n b
  refine ⟨z,hz,?_⟩
  exact hzb.symm ▸ hb

omit [CompactSpace M] [T2Space M] in
private theorem exists_form_of_germ_cocycle (hD : IsClosed D) (n : ℕ)
    (z : global M ⟶ (supported E M D hD).complex.X n) :
    ∃ β : Form E M n, formCocycle E M n β = z ≫ (inclusion E M D hD).f n ∧
      ∃ U : Opens M, D ⊆ U ∧ SmoothManifoldForm.onOpen U β = 0 := by
  let F : ComplexSheaves (TopCat.of M) := formSheaf E M n
  let ι : (J M D).obj F ⟶ F := (extensionInclusion (X := TopCat.of M) D).app F
  let s : ((J M D).obj F).obj.obj (op ⊤) := constantHomSectionsLinearEquiv ((J M D).obj F) z
  let b : F.obj.obj (op ⊤) := ι.hom.app (op ⊤) s
  let β : Form E M n := Open.SmoothOpenManifoldForm.toGlobal b
  refine ⟨β,?_,?_⟩
  · have hb : constantHomSectionsLinearEquiv F (z ≫ (inclusion E M D hD).f n) = b :=
      constantHomSectionsLinearEquiv_naturality z ι
    apply (constantHomSectionsLinearEquiv F).injective
    rw [hb]
    change constantHomSectionsLinearEquiv F ((constantHomSectionsLinearEquiv F).symm
      (SmoothManifoldForm.onOpen ⊤ β)) = b
    rw [LinearEquiv.apply_symm_apply, Open.SmoothOpenManifoldForm.onOpen_toGlobal]
  · obtain ⟨U,hle,hU,hzU⟩ := exists_open_restriction_eq_zero (X := TopCat.of M) D F ⊤ s
    refine ⟨U,(fun x hx => hU ⟨hx,trivial⟩),?_⟩
    have hr : Open.SmoothOpenManifoldForm.restrict hle b = 0 := hzU
    apply Open.SmoothOpenManifoldForm.ext
    intro x
    have h := congrArg (fun (s : Open.SmoothOpenManifoldForm E U n) => s x) hr
    simpa [β, SmoothManifoldForm.onOpen_apply, Open.SmoothOpenManifoldForm.toGlobal_apply,
      Open.SmoothOpenManifoldForm.restrict_apply] using h

theorem exists_supported_form (hD : IsClosed D) (n : ℕ)
    (a : Ext.{1} (global M) (coeff M) n)
    (ha : a.comp (Ext.mk₀ (Mumford.ClosedConstantExtension.restriction
      (X := TopCat.of M) D)) (add_zero n) = 0) :
    ∃ (β : Form E M n) (hβ : SmoothManifoldForm.d β = 0),
      formExt E M n β hβ = a ∧ ∃ U : Opens M, D ⊆ U ∧ SmoothManifoldForm.onOpen U β = 0 := by
  obtain ⟨z,hz,hza⟩ := exists_lifted_cocycle E M D hD n a ha
  obtain ⟨β,hβ,w⟩ := exists_form_of_germ_cocycle E M D hD n z
  let f := inclusion E M D hD
  have hcl : (z ≫ f.f n) ≫ (ambient E M).complex.d n (n + 1) = 0 := by
    rw [Category.assoc, f.comm, ← Category.assoc, hz, zero_comp]
  have hc : SmoothManifoldForm.d β = 0 := (formCocycle_closed_iff E M n β).1 (by rwa [hβ])
  refine ⟨β,hc,?_,w⟩
  have he := cocycleExt_naturality.{1,0,1} (C := ComplexSheaves (TopCat.of M))
      (supported E M D hD) (ambient E M)
      ((extensionInclusion (X := TopCat.of M) D).app (coeff M)) f
      (inclusion_normalization E M D hD) n z hz
  have hf : formExt E M n β hc = cocycleExt.{1,0,1} (C := ComplexSheaves (TopCat.of M))
      (ambient E M) n (z ≫ f.f n) hcl := by
    unfold formExt
    congr 1
  exact hf.trans (he.trans hza)

#print axioms exists_supported_form

end
end Mumford.GermSupportedSmoothRepresentative
