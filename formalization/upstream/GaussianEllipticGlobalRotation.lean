import MumfordUpstream.GaussianEllipticRotationDifferential
import MumfordUpstream.GaussianEllipticOneFormRank
import MumfordUpstream.GaussianEllipticHodgeRank
import OAI.AlgebraicGeometry.Comparison.Betti.Analytic.CohomologyNaturality
import MumfordUpstream.AlgebraicOneFormPullback
import MumfordUpstream.AlgebraicFirstFiltrationClassPullback

/-! The Weierstrass rotation on the section of the actual finite chart. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.AlgebraicOneFormPullback MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
open MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev X := compactCurve .E₀
private abbrev S := compactOver .E₀
private abbrev U := ellipticChartOpen false
private abbrev R (W : X.Opens) := (sectionAlgebras ℂ S).obj (op W)

local instance : MetrizableSpace (OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints S) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable (compactAuxiliaryVariety .E₀)
local instance : IsIntegral S.left := (compactAuxiliaryVariety .E₀).property
local instance : Smooth S.hom := (compactAuxiliaryVariety .E₀).presentation.smooth
local instance : IsProper S.hom := compactStructureMap_isProper .E₀

/-- The native algebraic pullback fixes the finite open and acts on its
regular Weierstrass form by the inverse Gaussian character. -/
theorem compactEllipticLocalForm_deck
    (t : X ≅ X) (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (hj : (ellipticChartInclusion false).left ≫ t.hom =
      Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫ (ellipticChartInclusion false).left)
    (hU : t.hom ⁻¹ᵁ U = U) :
    let f : S ⟶ S := Over.homMk t.hom ht
    EllipticOneForms.presheaf.map (homOfLE hU.ge).op
        (exteriorPullback f U (compactEllipticLocalForm false)) =
      (show Γ(X,U) from algebraMap ℂ (R U) (-Complex.I)) • compactEllipticLocalForm false := by
  let f : S ⟶ S := Over.homMk t.hom ht
  let W := t.hom ⁻¹ᵁ U
  let r₁ : R W ⟶ R U := (sectionAlgebras ℂ S).map (homOfLE hU.ge).op
  let r₂ : R U ⟶ R W := CommAlgCat.ofHom (Algebraic.Sheaves.sectionPullback f U)
  let e := (ellipticChartSectionsEquiv false).toAlgHom
  let ω := kaehlerChartPullback e ellipticAffineDifferential
  let z := exteriorPower.ιMulti (R U) 1 (fun _ => ω)
  have hq : r₁.hom.comp (r₂.hom.comp e) = e.comp ellipticAffineRotation := by
    ext a
    exact DFunLike.congr_fun (ellipticAffineRotation_on_sections t hj hU) a
  have hRaw := exteriorPullback_raw f U z
  change exteriorPullback f U (nativeExteriorSection S 1 U z) =
    nativeExteriorSection S 1 W (formsMap r₂ 1 z) at hRaw
  have hLoc : compactEllipticLocalForm false = nativeExteriorSection S 1 U z :=
    compactEllipticLocalForm_eq false
  dsimp only
  rw [hLoc, hRaw, nativeExteriorSection_restrict]
  change nativeExteriorSection S 1 U (formsMap r₁ 1 (formsMap r₂ 1 z)) = _
  have h₂ := formsMap_mk r₂ 1 (fun _ => ω)
  have h₁ := formsMap_mk r₁ 1 (fun _ => oneFormsMap r₂ ω)
  change nativeExteriorSection S 1 U (formsMap r₁ 1
    (formsMap r₂ 1 (exteriorPower.ιMulti (R U) 1 (fun _ => ω)))) = _
  rw [h₂, h₁]
  have hOmega : kaehlerChartPullback r₁.hom (kaehlerChartPullback r₂.hom ω) =
      (algebraMap ℂ (R U) (-Complex.I)) • ω := by
    change kaehlerChartPullback r₁.hom (kaehlerChartPullback r₂.hom
      (kaehlerChartPullback e ellipticAffineDifferential)) = _
    rw [← kaehlerChartPullback_comp, ← kaehlerChartPullback_comp, AlgHom.comp_assoc, hq,
      kaehlerChartPullback_comp, ellipticAffineDifferential_deck, kaehlerChartPullback_smul,
      ← map_neg]
    exact congrArg (fun c : R U => c • ω) (e.commutes (-Complex.I))
  have hΩ : oneFormsMap r₁ (oneFormsMap r₂ ω) = _ := hOmega
  rw [hΩ, show (fun _ : Fin 1 => (algebraMap ℂ (R U) (-Complex.I)) • ω) =
    (fun i => (fun _ : Fin 1 => algebraMap ℂ (R U) (-Complex.I)) i • (fun _ => ω) i) from rfl]
  rw [(exteriorPower.ιMulti (R U) 1).map_smul_univ, Fin.prod_univ_one]
  exact nativeExteriorSection_smul S 1 U _ z

/-- The compact differential glued from the two Weierstrass charts
has inverse Gaussian character on the original compact curve. -/
theorem exists_compactEllipticGlobalForm_deck_with_chart :
    ∃ (t : X ≅ X) (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
      (σ : Γ(EllipticOneForms, ⊤)),
      let f : S ⟶ S := Over.homMk t.hom ht
      compactAuxiliaryGenericPoint .E₀ ≫ t.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryWeierstrassDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E₀ ∧
      (ellipticChartInclusion false).left ≫ t.hom =
        Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫ (ellipticChartInclusion false).left ∧
      EllipticOneForms.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ =
        compactEllipticLocalForm false ∧
      (EllipticOneForms.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ f.left ⁻¹ᵁ ⊤ by simp)).op
        (exteriorPullback f ⊤ σ)) = (show Γ(X,⊤) from algebraMap ℂ (R ⊤) (-Complex.I)) • σ := by
  obtain ⟨t,ht,hξ,hj,hU⟩ := exists_compactEllipticRotation_preserves_finite_chart
  obtain ⟨s,hs⟩ := exists_compactEllipticInvariantDifferential
  let σ : Γ(EllipticOneForms, ⊤) := s.app ⊤ (1 : Γ(X,⊤))
  let f : S ⟶ S := Over.homMk t.hom ht
  let i : U ⟶ (⊤ : X.Opens) := homOfLE le_top
  let j := ((TopologicalSpace.Opens.map f.left.base).map i).op
  let p : op (f.left ⁻¹ᵁ (⊤ : X.Opens)) ⟶ op (⊤ : X.Opens) :=
    (homOfLE (show (⊤ : X.Opens) ≤ f.left ⁻¹ᵁ ⊤ by simp)).op
  let q : op (f.left ⁻¹ᵁ U) ⟶ op U := (homOfLE hU.ge).op
  let M := EllipticOneForms.presheaf
  have hσ : M.map i.op σ = compactEllipticLocalForm false := by
    have hh := (PresheafOfModules.naturality_apply s.val i.op (1 : Γ(X,⊤))).symm
    change M.map i.op σ = s.app U ((X.presheaf.map i.op) (1 : Γ(X,⊤))) at hh
    rw [map_one] at hh
    exact hh.trans (hs false)
  refine ⟨t,ht,σ,hξ,hj,hσ,?_⟩
  apply compactEllipticOneForms_restrict_injective
  change M.map i.op (M.map p (exteriorPullback f ⊤ σ)) =
    M.map i.op ((show Γ(X,⊤) from algebraMap ℂ (R ⊤) (-Complex.I)) • σ)
  have hc : p ≫ i.op = j ≫ q := Subsingleton.elim _ _
  have hj' : M.map j (exteriorPullback f ⊤ σ) =
      exteriorPullback f U (M.map i.op σ) := exteriorPullback_restrict f i σ
  have hSc : (X.presheaf.map i.op) (algebraMap ℂ (R ⊤) (-Complex.I)) =
      algebraMap ℂ (R U) (-Complex.I) := ((sectionAlgebras ℂ S).map i.op).hom.commutes _
  let ξ := exteriorPullback f ⊤ σ
  have hComp : M.map i.op (M.map p ξ) = M.map q (M.map j ξ) :=
    (M.map_comp_apply p i.op ξ).symm.trans
      ((congrArg (fun k => M.map k ξ) hc).trans (M.map_comp_apply j q ξ))
  have hMul : M.map i.op ((show Γ(X,⊤) from algebraMap ℂ (R ⊤) (-Complex.I)) • σ) =
      (show Γ(X,U) from (X.presheaf.map i.op) (algebraMap ℂ (R ⊤) (-Complex.I))) • M.map i.op σ :=
    PresheafOfModules.map_smul EllipticOneForms.val i.op (algebraMap ℂ (R ⊤) (-Complex.I)) σ
  rw [hComp, hj', hMul, hσ]
  exact (compactEllipticLocalForm_deck t ht hj hU).trans
    (congrArg (fun c : Γ(X,U) => c • compactEllipticLocalForm false) hSc.symm)

theorem exists_compactEllipticGlobalForm_deck :
    ∃ (t : X ≅ X) (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
      (σ : Γ(EllipticOneForms, ⊤)),
      let f : S ⟶ S := Over.homMk t.hom ht
      EllipticOneForms.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ =
        compactEllipticLocalForm false ∧
      (EllipticOneForms.presheaf.map (homOfLE (show (⊤ : X.Opens) ≤ f.left ⁻¹ᵁ ⊤ by simp)).op
        (exteriorPullback f ⊤ σ)) = (show Γ(X,⊤) from algebraMap ℂ (R ⊤) (-Complex.I)) • σ := by
  obtain ⟨t,ht,σ,_,_,hσ,hGlobal⟩ := exists_compactEllipticGlobalForm_deck_with_chart
  exact ⟨t,ht,σ,hσ,hGlobal⟩

/-- The inverse Gaussian character occurs on a nonzero closed global
de Rham class of the actual compact elliptic factor. Its Betti image
has the same character under the actual compact rotation. -/
theorem exists_compactEllipticHolomorphicBettiClass_deck_with_chart :
    ∃ (t : X ≅ X) (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
      (a : Algebraic.Sheaves.algebraicDeRham S 1),
      let f : S ⟶ S := Over.homMk t.hom ht
      let β := Algebraic.Map.algebraicDeRhamBettiMap S 1 a
      compactAuxiliaryGenericPoint .E₀ ≫ t.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryWeierstrassDeck.toRingHom) ≫ compactAuxiliaryGenericPoint .E₀ ∧
      (ellipticChartInclusion false).left ≫ t.hom =
        Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫ (ellipticChartInclusion false).left ∧
      a ≠ 0 ∧ β ≠ 0 ∧ OpenForms.algebraicDeRhamPullback f 1 a = (-Complex.I) • a ∧
        Algebraic.Sheaves.bettiPullback f 1 β = (-Complex.I) • β ∧
        Smooth.ReferenceCongruence.bettiDownEquiv S 1 β ∈
          (compactAuxiliaryVariety .E₀).pureBettiSubspace 1 0 := by
  obtain ⟨t,ht,σ,hξ,hj,hσ,hGlobal⟩ := exists_compactEllipticGlobalForm_deck_with_chart
  let f : S ⟶ S := Over.homMk t.hom ht
  let : IsIso f.left := t.isIso_hom
  let : IsOpenImmersion f.left := inferInstance
  let E := Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso S 1
  let c := (-Complex.I : ℂ)
  let p : op (⊤ : X.Opens) ⟶ op (⊤ : X.Opens) :=
    (homOfLE (show (⊤ : X.Opens) ≤ f.left ⁻¹ᵁ ⊤ by simp)).op
  have hId : p = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
  have hα : exteriorPullback f ⊤ σ =
      (show Γ(X,⊤) from algebraMap ℂ (R ⊤) c) • σ := by
    change EllipticOneForms.val.map p (exteriorPullback f ⊤ σ) = _ at hGlobal
    rw [hId, PresheafOfModules.map_id] at hGlobal
    exact hGlobal
  let z : ((Algebraic.Sheaves.algebraicDeRhamSheafComplex S).X 1).obj.obj (op ⊤) :=
    E.hom.hom.app (op ⊤) σ
  have hE : E.hom.hom.app (op ⊤) (exteriorPullback f ⊤ σ) = pullback f ⊤ z := by
    change E.hom.hom.app (op ⊤) (E.inv.hom.app (op ⊤) (pullback f ⊤ z)) = _
    exact ConcreteCategory.congr_hom (congrArg (fun g => g.hom.app (op (⊤ : X.Opens))) E.inv_hom_id) _
  have hz : pullback f ⊤ z = c • z :=
    hE.symm.trans ((congrArg (fun w => E.hom.hom.app (op (⊤ : X.Opens)) w) hα).trans
      (compactElliptic_readForm_smul c σ))
  have hσ₀ : σ ≠ 0 := fun h => compactEllipticFiniteLocalForm_ne_zero (by
    simpa only [h, map_zero] using hσ.symm)
  let : IsIso (E.hom.hom.app (op (⊤ : X.Opens))) := inferInstance
  have hz₀ : z ≠ 0 := fun h => hσ₀
    ((ConcreteCategory.bijective_of_isIso (E.hom.hom.app (op (⊤ : X.Opens)))).1
      (h.trans (map_zero _).symm))
  let e := firstTruncationGlobalSectionEquiv S
  let u : firstTruncationClosedRepresentatives S :=
    ⟨e.symm z, smoothCurveFirstTruncation_closed S compactEllipticDifferentialDimension _⟩
  have hu : e u.val = z := e.apply_symm_apply z
  have hu₀ : u ≠ 0 := by
    intro h
    have h' := congrArg (fun a : firstTruncationClosedRepresentatives S => e a.val) h
    exact hz₀ (hu.symm.trans (h'.trans (map_zero e)))
  have hAction : firstTruncationClosedPullback f u = c • u := by
    apply Subtype.ext
    apply e.injective
    change e (firstTruncationRepresentativePullback f u.val) = e (c • u.val)
    rw [firstTruncationRepresentativePullback_globalSection, map_smul, hu]
    exact hz
  let a := firstTruncationClosedClass S u
  have ha : OpenForms.algebraicDeRhamPullback f 1 a = c • a := by
    have h : OpenForms.algebraicDeRhamPullback f 1 a =
        firstTruncationClosedClass S (firstTruncationClosedPullback f u) := by
      simpa only [firstTruncationClosedClass_apply,a,firstTruncationClosedPullback,
        LinearMap.coe_mk,AddHom.coe_mk] using
        algebraicFirstFiltrationClass_pullback f u.val (firstTruncationClosedRepresentatives_closed S u)
    rw [h, hAction, map_smul]
  have ha₀ : a ≠ 0 := fun h => hu₀ ((firstTruncationClosedClass_injective S
    compactEllipticGlobalConstants_bijective.2) (h.trans (map_zero _).symm))
  let : IsIso (Algebraic.Map.algebraicDeRhamBettiMap S 1) :=
    Projective.Concrete.projectivePresentation_algebraicDeRhamBettiMap_isIso S
      (compactCurve_projectivePresentation_nonempty .E₀).some 1
  let cmp := Algebraic.Map.algebraicDeRhamBettiMap S 1
  refine ⟨t,ht,a,hξ,hj,ha₀, fun h => ha₀ ((ConcreteCategory.bijective_of_isIso cmp).1
    (h.trans (map_zero cmp.hom).symm)), ha, ?_, ?_⟩
  · have hNat := ConcreteCategory.congr_hom
      (Analytic.CohomologyNaturality.algebraicDeRhamBettiMap_naturality f 1) a
    change cmp (OpenForms.algebraicDeRhamPullback f 1 a) =
      Algebraic.Sheaves.bettiPullback f 1 (cmp a) at hNat
    rw [ha, map_smul cmp.hom] at hNat
    exact hNat.symm
  · rw [← integralProjectiveBetti_H1_algebraicFilteredImage_eq_pure (compactAuxiliaryVariety .E₀)]
    have hF : a ∈ filtration66 S 1 1 := by
      rw [← firstTruncationClosedClass_range]
      exact ⟨u,rfl⟩
    exact ⟨a,hF,rfl⟩

theorem exists_compactEllipticHolomorphicBettiClass_deck :
    ∃ (t : X ≅ X) (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
      (a : Algebraic.Sheaves.algebraicDeRham S 1),
      let f : S ⟶ S := Over.homMk t.hom ht
      let β := Algebraic.Map.algebraicDeRhamBettiMap S 1 a
      a ≠ 0 ∧ β ≠ 0 ∧ OpenForms.algebraicDeRhamPullback f 1 a = (-Complex.I) • a ∧
        Algebraic.Sheaves.bettiPullback f 1 β = (-Complex.I) • β ∧
        Smooth.ReferenceCongruence.bettiDownEquiv S 1 β ∈
          (compactAuxiliaryVariety .E₀).pureBettiSubspace 1 0 := by
  obtain ⟨t,ht,a,_,_,ha,hβ,hpull,hDeck,hHodge⟩ := exists_compactEllipticHolomorphicBettiClass_deck_with_chart
  exact ⟨t,ht,a,ha,hβ,hpull,hDeck,hHodge⟩

theorem exists_compactEllipticDeRhamBettiClass_deck :
    ∃ (t : X ≅ X) (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
      (a : Algebraic.Sheaves.algebraicDeRham S 1),
      let f : S ⟶ S := Over.homMk t.hom ht
      let β := Algebraic.Map.algebraicDeRhamBettiMap S 1 a
      a ≠ 0 ∧ β ≠ 0 ∧ OpenForms.algebraicDeRhamPullback f 1 a = (-Complex.I) • a ∧
        Algebraic.Sheaves.bettiPullback f 1 β = (-Complex.I) • β := by
  obtain ⟨t,ht,a,ha,hb,hc,hd,_⟩ := exists_compactEllipticHolomorphicBettiClass_deck
  exact ⟨t,ht,a,ha,hb,hc,hd⟩

#print axioms compactEllipticLocalForm_deck
#print axioms exists_compactEllipticGlobalForm_deck
#print axioms exists_compactEllipticHolomorphicBettiClass_deck
#print axioms exists_compactEllipticDeRhamBettiClass_deck

end
end MumfordUpstream.GaussianAuxiliaryCurves
