import OAI.AlgebraicGeometry.SheafCohomology.AffineH
import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Term

/-! Analytification carries multiplication by a global algebraic function
to multiplication by the corresponding holomorphic function. -/

namespace MumfordUpstream.AnalyticGlobalSmul

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.AffineH.Projective
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev H := StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev P := StructureMorphism.algebraicToHolomorphicStructureSheaf X
private abbrev R := StructureMorphism.holomorphicModuleDirectImage X
private abbrev L := StructureMorphism.algebraicModuleHolomorphicAnalytification X

omit [IsIntegral X.left] [Smooth X.hom] in
private theorem analyticOpen_le_analyticTop (U : Opens (schemeComplexPoints X)) :
    U ≤ Open.AffineIsoEvaluation.analyticOpen X ⊤ := fun _ _ => trivial

def analyticGlobalFunctionOn (r : Γ(X.left,⊤)) (U : Opens (schemeComplexPoints X)) :
    (H X).obj.obj (op U) :=
  (H X).obj.map (homOfLE (analyticOpen_le_analyticTop X U)).op ((P X).hom.app (op ⊤) r)

theorem analyticGlobalFunctionOn_restrict (r : Γ(X.left,⊤)) {U V : Opens (schemeComplexPoints X)}
    (k : U ≤ V) : (H X).obj.map (homOfLE k).op (analyticGlobalFunctionOn X r V) =
      analyticGlobalFunctionOn X r U := by
  rw [analyticGlobalFunctionOn,analyticGlobalFunctionOn,← ConcreteCategory.comp_apply,← Functor.map_comp]
  exact ConcreteCategory.congr_hom ((H X).obj.congr_map (Subsingleton.elim _ _)) _

theorem analyticGlobalFunctionOn_of_algebraicOpen (r : Γ(X.left,⊤)) (U : X.left.Opens) :
    analyticGlobalFunctionOn X r (Open.AffineIsoEvaluation.analyticOpen X U) =
      (P X).hom.app (op U) (X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) := by
  let k := (homOfLE (show U ≤ ⊤ from le_top)).op
  exact (ConcreteCategory.congr_hom ((P X).hom.naturality k) r).symm

theorem analyticGlobalFunctionOn_value (r : Γ(X.left,⊤)) (U : Opens (schemeComplexPoints X)) (x : U) :
    (show C^∞⟮𝓘(ℂ, RegularSmoothness.NativeModel X), U; 𝓘(ℂ), ℂ⟯ from analyticGlobalFunctionOn X r U) x =
      RegularFunctions.globalEvaluation x.val r := by
  let V : X.left.Opens := ⊤
  let y : Open.AffineIsoEvaluation.analyticOpen X V := ⟨x.val, trivial⟩
  let o := Open.AffineIsoEvaluation.openPointHomeomorph X V
  let z := o.symm y
  let a := Open.AffineIsoEvaluation.openInclusion X V
  have hz : schemeComplexPoints.map a z = x.val := congrArg Subtype.val (o.apply_symm_apply y)
  have ha : a.left.appTop = V.topIso.inv :=
    (a.left.app_eq_appLE (U := ⊤)).trans (Open.AffineIsoEvaluation.openTopIso_appLE X V)
  change RegularFunctions.globalEvaluation z (V.topIso.inv r) = RegularFunctions.globalEvaluation x.val r
  calc
    _ = RegularFunctions.globalEvaluation z (a.left.appTop r) :=
      congrArg (RegularFunctions.globalEvaluation z) (ConcreteCategory.congr_hom ha.symm r)
    _ = RegularFunctions.globalEvaluation (schemeComplexPoints.map a z) r :=
      (RegularFunctions.globalEvaluation_map a z r).symm
    _ = _ := congrArg (fun w => RegularFunctions.globalEvaluation w r) hz

/-- Multiplication by a realized global regular function, as a morphism
of modules over the native analytic structure sheaf. -/
def analyticGlobalSmulHom (M : SheafOfModules.{0} (H X)) (r : Γ(X.left,⊤)) : M ⟶ M where
  val := {
    app U := by
      let R₀ := (H X).obj.obj U
      let : CommRing R₀ := inferInstanceAs (CommRing C^∞⟮𝓘(ℂ, RegularSmoothness.NativeModel X),
        U.unop; 𝓘(ℂ), ℂ⟯)
      exact ModuleCat.ofHom (R := R₀) (X := M.val.obj U) (Y := M.val.obj U)
        { toFun := fun m => analyticGlobalFunctionOn X r U.unop • m
          map_add' := smul_add _
          map_smul' := fun a m => by
            change analyticGlobalFunctionOn X r U.unop • (a • m) =
              a • (analyticGlobalFunctionOn X r U.unop • m)
            exact smul_comm _ _ _ }
    naturality {U V} k := by
      apply ConcreteCategory.hom_ext
      intro m
      change analyticGlobalFunctionOn X r V.unop • M.val.map k m =
        M.val.map k (analyticGlobalFunctionOn X r U.unop • m)
      rw [M.val.map_smul]
      apply congrArg (· • M.val.map k m)
      have hk : k = (homOfLE (leOfHom k.unop)).op := Subsingleton.elim _ _
      rw [hk,analyticGlobalFunctionOn_restrict] }

theorem analyticGlobalSmulHom_apply (M : SheafOfModules.{0} (H X)) (r : Γ(X.left,⊤))
    (U : Opens (schemeComplexPoints X)) (m : M.val.obj (op U)) :
    (analyticGlobalSmulHom X M r).val.app (op U) m = analyticGlobalFunctionOn X r U • m := rfl

theorem analytification_map_globalSmulHom (M : X.left.Modules) (r : Γ(X.left,⊤)) :
    (L X).map (globalSmulHom M r) = analyticGlobalSmulHom X ((L X).obj M) r := by
  let a := StructureMorphism.holomorphicModuleAnalytificationAdjunction X
  let u := a.unit.app M
  let m := globalSmulHom M r
  let h := analyticGlobalSmulHom X ((L X).obj M) r
  apply (a.homEquiv M ((L X).obj M)).injective
  rw [a.homEquiv_unit,a.homEquiv_unit]
  have hn : m ≫ u = u ≫ (R X).map ((L X).map m) := a.unit.naturality m
  change u ≫ (R X).map ((L X).map m) = u ≫ (R X).map h
  rw [← hn]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro v
  let rU := X.left.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op r
  let z : ((L X).obj M).val.obj (op (Open.AffineIsoEvaluation.analyticOpen X U.unop)) := u.val.app U v
  change u.val.app U (rU • v) =
    analyticGlobalFunctionOn X r (Open.AffineIsoEvaluation.analyticOpen X U.unop) • z
  rw [analyticGlobalFunctionOn_of_algebraicOpen]
  exact (u.val.app U).hom.map_smul rU v

theorem analyticGlobalSmulHom_naturality {M N : SheafOfModules.{0} (H X)} (f : M ⟶ N) (r : Γ(X.left,⊤)) :
    analyticGlobalSmulHom X M r ≫ f = f ≫ analyticGlobalSmulHom X N r := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro v
  exact (f.val.app U).hom.map_smul (analyticGlobalFunctionOn X r U.unop) v

#print axioms analytification_map_globalSmulHom
#print axioms analyticGlobalFunctionOn_value

end
end MumfordUpstream.AnalyticGlobalSmul
