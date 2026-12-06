import MumfordUpstream.ModuleOpenMapIso
import MumfordUpstream.CartierPoleMapFromSquare
import OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealPullbackIso
import OAI.AlgebraicGeometry.SheafCohomology.Projective.InvertibleFinitePresentation

/-! Local detection of invertibility of the Cartier ideal map on an
open where the inverse-image ideal agrees with the actual ideal. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

private abbrev I {X Z : Scheme.{0}} (c : Z ⟶ X) :=
  SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev C {X Z : Scheme.{0}} (c : Z ⟶ X) :=
  Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals c

variable {X Z Y W : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    (j : W ⟶ Y) [IsClosedImmersion j] (f : Y ⟶ X) (g : W ⟶ Z) (h : g ≫ i = j ≫ f)

private theorem idealPullback_affine_surjective_of_kernel_eq
    (U : X.affineOpens) (V : Y.affineOpens) (hV : V.1 ≤ f ⁻¹ᵁ U.1)
    (he : RingHom.ker (j.app V.1).hom = (RingHom.ker (i.app U.1).hom).map (f.appLE U.1 V.1 hV).hom) :
    Function.Surjective ((IdealPullbackMap.BundleCycles.schemeIdealPullbackMap i j f g h).app V.1) := by
  let a := IdealPullbackMap.BundleCycles.schemeIdealPullbackMap i j f g h
  let θ := (IdealModule.BundleCycles.schemeIdealModuleSectionLinear j V.1).comp
    (LineBundle.MorphismCoordinate.Cycles.moduleSectionLinearMap a V.1)
  have hle : RingHom.ker (j.app V.1).hom ≤ θ.range := by
    rw [he]
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    let s := (IdealModule.BundleCycles.schemeIdealModuleSectionsIso i U.1).inv ⟨r,hr⟩
    let s' := Module.SectionPullbackComposition.BundleCycles.moduleSectionPullbackToOpen f (I i) U.1 V.1 hV s
    refine ⟨s',?_⟩
    have h₁ := IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply j V.1 (a.app V.1 s')
    have h₂ := IdealPullbackSections.BundleCycles.schemeIdealPullbackMap_sectionToOpen_image i j f g h U.1 V.1 hV s
    have h₃ := congrArg (f.appLE U.1 V.1 hV)
      (IdealModule.BundleCycles.schemeIdealModuleSectionsIso_inv_apply i U.1 ⟨r,hr⟩)
    exact h₁.trans (h₂.trans h₃)
  intro t
  obtain ⟨s,hs⟩ := hle (IdealModule.BundleCycles.schemeIdealModuleSectionLinear_mem j V.1 t)
  exact ⟨s,IdealModule.BundleCycles.schemeIdealModuleSectionLinear_injective j V.1 hs⟩

theorem cartierIdealPullbackMap_restrict_isIso_of_affine_kernel
    (hi : C i) (hj : C j) (O : Y.Opens)
    (he : ∀ (U : X.affineOpens) (V : Y.affineOpens) (hV : V.1 ≤ f ⁻¹ᵁ U.1), V.1 ≤ O →
      RingHom.ker (j.app V.1).hom = (RingHom.ker (i.app U.1).hom).map (f.appLE U.1 V.1 hV).hom) :
    IsIso ((Scheme.Modules.restrictFunctor O.ι).map
      (IdealPullbackMap.BundleCycles.schemeIdealPullbackMap i j f g h)) := by
  let L := (Cartier.IdealBundle.Cycles.cartierIdealLineBundle i hi).pullback f
  let M := Cartier.IdealBundle.Cycles.cartierIdealLineBundle j hj
  let a : L.sheaf ⟶ M.sheaf := IdealPullbackMap.BundleCycles.schemeIdealPullbackMap i j f g h
  let hL := cartierIdealModule_isInvertible i hi
  let hM := cartierIdealModule_isInvertible j hj
  let : L.sheaf.IsQuasicoherent := InvertibleFinitePresentation.invertible_quasicoherent (hL.pullback f)
  let : M.sheaf.IsQuasicoherent := InvertibleFinitePresentation.invertible_quasicoherent hM
  apply moduleMap_restrict_isIso_of_affine_neighborhoods a O
  intro x
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (show f x.val ∈ (⊤ : X.Opens) from trivial)
  let T := ((O ⊓ f ⁻¹ᵁ U) ⊓ L.trivializingOpen x.val) ⊓ M.trivializingOpen x.val
  have hxT : x.val ∈ T := ⟨⟨⟨x.property,hxU⟩,L.mem_trivializingOpen _⟩,M.mem_trivializingOpen _⟩
  obtain ⟨V,hV,hxV,hVT⟩ := exists_isAffineOpen_mem_and_subset hxT
  have hVO : V ≤ O := hVT.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have hVU : V ≤ f ⁻¹ᵁ U := hVT.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  let eL := L.sectionFrame x.val V (hVT.trans (inf_le_left.trans inf_le_right))
  let eM := M.sectionFrame x.val V (hVT.trans inf_le_right)
  have ha := idealPullback_affine_surjective_of_kernel_eq i j f g h
    ⟨U,hU⟩ ⟨V,hV⟩ hVU (he ⟨U,hU⟩ ⟨V,hV⟩ hVU hVO)
  let θ := eM.toLinearMap.comp ((LineBundle.MorphismCoordinate.Cycles.moduleSectionLinearMap a V).comp eL.symm.toLinearMap)
  have hθ : Function.Surjective θ := eM.surjective.comp (ha.comp eL.symm.surjective)
  refine ⟨V,hVO,hxV,hV,?_,ha⟩
  intro s t hst
  apply eL.injective
  apply (LineBundle.SurjectiveIso.Cycles.rankOneLinearMap_bijective_of_surjective θ hθ).injective
  change eM (a.app V (eL.symm (eL s))) = eM (a.app V (eL.symm (eL t)))
  rw [eL.symm_apply_apply,eL.symm_apply_apply]
  change a.app V s = a.app V t at hst
  exact congrArg eM hst

#print axioms cartierIdealPullbackMap_restrict_isIso_of_affine_kernel

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
