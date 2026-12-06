import MumfordUpstream.GaussianEllipticCotangentLine
import MumfordUpstream.AlgebraicOneFormPullback
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The actual global algebraic one-forms of the compact Gaussian
auxiliary elliptic curve have dimension one. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.AlgebraicOneFormPullback MumfordUpstream.CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Proper.IntegralGlobalSections

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev S := compactOver .E₀
private abbrev X := compactCurve .E₀
private abbrev R (U : X.Opens) := (sectionAlgebras ℂ S).obj (op U)
private abbrev L : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of X) :=
  (Algebraic.Sheaves.algebraicDeRhamSheafComplex S).X 1
private abbrev g := (Exterior.ModuleForget.exteriorFormsModuleSheafForgetIso S 1).hom.hom

private abbrev readForm (U : X.Opens) (v : Γ(EllipticOneForms,U)) : L.obj.obj (op U) :=
  g.app (op U) v

private theorem forget_smul_on_chart (i : Bool) (a : ℂ) (v : Γ(EllipticOneForms, ellipticChartOpen i)) :
    let U := ellipticChartOpen i
    readForm U ((show Γ(X,U) from algebraMap ℂ (R U) a) • v) = a • readForm U v := by
  dsimp only
  let U := ellipticChartOpen i
  obtain ⟨w₀,rfl⟩ := ellipticChart_nativeExterior_surjective i v
  let w : (formsPresheaf ℂ S 1).obj (op U) := w₀
  let w' : (formsPresheaf ℂ S 1).obj (op U) := a • w
  have hn : nativeExteriorSection S 1 U w' =
      (show Γ(X,U) from algebraMap ℂ (R U) a) • nativeExteriorSection S 1 U w :=
    nativeExteriorSection_smul S 1 U _ w
  refine (congrArg (readForm U) hn.symm).trans ?_
  change readForm U (nativeExteriorSection S 1 U w') =
    a • readForm U (nativeExteriorSection S 1 U w)
  have hRead (t : (formsPresheaf ℂ S 1).obj (op U)) :
      readForm U (nativeExteriorSection S 1 U t) = rawExteriorSectionLinear S U t :=
    (rawExteriorSection_eq S U t).trans (rawExteriorSectionLinear_apply S U t).symm
  rw [hRead,hRead,map_smul]

theorem compactElliptic_readForm_smul (a : ℂ) (v : Γ(EllipticOneForms, ⊤)) :
    readForm ⊤ ((show Γ(X,⊤) from algebraMap ℂ (R ⊤) a) • v) = a • readForm ⊤ v := by
  have hcov : (⊤ : X.Opens) ≤ ⨆ i, ellipticChartOpen i := by
    intro x _
    obtain ⟨i,hi⟩ := ellipticChartOpen_covers x
    exact le_iSup ellipticChartOpen i hi
  apply L.eq_of_locally_eq' ellipticChartOpen ⊤ (fun _ => homOfLE le_top) hcov
  intro i
  let U := ellipticChartOpen i
  let t : op (⊤ : X.Opens) ⟶ op U := (homOfLE le_top).op
  let : Module Γ(X,U) Γ(EllipticOneForms,U) := (EllipticOneForms.val.obj (op U)).isModule
  let vU : Γ(EllipticOneForms,U) := EllipticOneForms.val.map t v
  have hR : (X.ringCatSheaf.obj.map t) (algebraMap ℂ (R ⊤) a) = algebraMap ℂ (R U) a :=
    ((sectionAlgebras ℂ S).map t).hom.commutes a
  have hN (w : Γ(EllipticOneForms, ⊤)) :
      L.obj.map t (readForm ⊤ w) = readForm U (EllipticOneForms.val.map t w) :=
    ConcreteCategory.congr_hom (g.naturality t).symm w
  change L.obj.map t (readForm ⊤ ((show Γ(X,⊤) from algebraMap ℂ (R ⊤) a) • v)) =
    L.obj.map t (a • readForm ⊤ v)
  rw [map_smul (L.obj.map t).hom,hN,hN]
  let scalar (b : Γ(X,U)) : Γ(EllipticOneForms,U) := b • vU
  let r : Γ(X,U) := (X.ringCatSheaf.obj.map t) (algebraMap ℂ (R ⊤) a)
  have hp : EllipticOneForms.val.map t ((show Γ(X,⊤) from algebraMap ℂ (R ⊤) a) • v) =
      scalar r :=
    PresheafOfModules.map_smul EllipticOneForms.val t (algebraMap ℂ (R ⊤) a) v
  exact (congrArg (readForm U) hp).trans
    ((congrArg (fun b : Γ(X,U) => readForm U (scalar b)) hR).trans
      (forget_smul_on_chart i a vU))

private def globalSectionMap (e : SheafOfModules.unit X.ringCatSheaf ≅ EllipticOneForms) :
    ℂ →ₗ[ℂ] L.obj.obj (op ⊤) where
  toFun a := readForm ⊤ (e.hom.val.app (op ⊤) (algebraMap ℂ (R ⊤) a))
  map_add' a b := by
    change g.app _ (e.hom.val.app _ (algebraMap ℂ (R ⊤) (a+b))) = _
    rw [map_add,map_add,map_add]
  map_smul' a b := by
    change readForm ⊤ (e.hom.val.app (op ⊤) (algebraMap ℂ (R ⊤) (a*b))) =
       a • readForm ⊤ (e.hom.val.app (op ⊤) (algebraMap ℂ (R ⊤) b))
    rw [map_mul]
    change readForm ⊤ (e.hom.val.app (op ⊤)
      ((show Γ(X,⊤) from algebraMap ℂ (R ⊤) a) •
        (show Γ(X,⊤) from algebraMap ℂ (R ⊤) b))) = _
    rw [map_smul]
    exact compactElliptic_readForm_smul a _

theorem compactEllipticGlobalConstants_bijective :
    Function.Bijective (algebraMap ℂ (R ⊤)) := by
  let : IsProper (compactStructureMap .E₀) := compactStructureMap_isProper .E₀
  let f := compactStructureMap .E₀
  change Function.Bijective
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom)
  have h : f.appLE ⊤ ⊤ (by simp) = f.appTop := f.appLE_eq_app (U := ⊤)
  exact (congrArg (fun q : Γ(Spec (.of ℂ), ⊤) ⟶ Γ(X,⊤) =>
    Function.Bijective (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ q).hom)) h).mpr
    (properIntegral_globalConstants_bijective f)

/-- The dimension of (H^0(E_0,Omega^1)) is one for the original
Gaussian auxiliary curve. -/
theorem compactEllipticOneForms_finrank :
    Module.finrank ℂ (L.obj.obj (op ⊤)) = 1 := by
  obtain ⟨e⟩ := compactEllipticCotangentLine
  let : IsIso (e.hom.val.app (op ⊤)) := by
    change IsIso ((PresheafOfModules.evaluation X.ringCatSheaf.obj (op ⊤)).map
      ((SheafOfModules.forget X.ringCatSheaf).map e.hom))
    infer_instance
  let : IsIso (g.app (op ⊤)) := inferInstance
  have hb : Function.Bijective (globalSectionMap e) :=
    (ConcreteCategory.bijective_of_isIso (g.app (op ⊤))).comp
      ((ConcreteCategory.bijective_of_isIso (e.hom.val.app (op ⊤))).comp
        compactEllipticGlobalConstants_bijective)
  rw [← (LinearEquiv.ofBijective (globalSectionMap e) hb).finrank_eq, Module.finrank_self]

/-- A global regular differential of the original elliptic curve is
determined by its restriction to the finite chart. -/
theorem compactEllipticOneForms_restrict_injective :
    Function.Injective (EllipticOneForms.presheaf.map
      (homOfLE (le_top : ellipticChartOpen false ≤ ⊤)).op) := by
  obtain ⟨e⟩ := compactEllipticCotangentLine
  let U := ellipticChartOpen false
  let t : op (⊤ : X.Opens) ⟶ op U := (homOfLE le_top).op
  let E (V : X.Opens) := e.hom.val.app (op V)
  let : ∀ V, IsIso (E V) := fun V => inferInstanceAs
    (IsIso ((PresheafOfModules.evaluation X.ringCatSheaf.obj (op V)).map
      ((SheafOfModules.forget X.ringCatSheaf).map e.hom)))
  let : Nontrivial (R U) := by
    refine ⟨⟨0,1,fun h => ?_⟩⟩
    have h' := congrArg (fun z : R U =>
      ellipticChartToField false ((ellipticChartSectionsEquiv false).symm z)) h
    exact zero_ne_one (by simpa only [map_zero, map_one] using h')
  have hChart : Function.Injective (algebraMap ℂ (R U)) := (algebraMap ℂ (R U)).injective
  have hTop : Function.Surjective (fun c : ℂ => E ⊤ (algebraMap ℂ (R ⊤) c)) :=
    (ConcreteCategory.bijective_of_isIso (E ⊤)).2.comp compactEllipticGlobalConstants_bijective.2
  have hNat (c : ℂ) : EllipticOneForms.presheaf.map t (E ⊤ (algebraMap ℂ (R ⊤) c)) =
      E U (algebraMap ℂ (R U) c) := by
    refine (PresheafOfModules.naturality_apply e.hom.val t _).symm.trans ?_
    exact congrArg (fun z : R U => E U z) (((sectionAlgebras ℂ S).map t).hom.commutes c)
  intro x y hxy
  obtain ⟨a,rfl⟩ := hTop x
  obtain ⟨b,rfl⟩ := hTop y
  change EllipticOneForms.presheaf.map t (E ⊤ (algebraMap ℂ (R ⊤) a)) =
    EllipticOneForms.presheaf.map t (E ⊤ (algebraMap ℂ (R ⊤) b)) at hxy
  rw [hNat,hNat] at hxy
  have hab := hChart ((ConcreteCategory.bijective_of_isIso (E U)).1 hxy)
  rw [hab]

#print axioms compactEllipticOneForms_finrank
#print axioms compactEllipticOneForms_restrict_injective

end

end MumfordUpstream.GaussianAuxiliaryCurves
