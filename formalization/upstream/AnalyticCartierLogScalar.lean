import MumfordUpstream.AnalyticHolomorphicModuleScalar
import MumfordUpstream.AnalyticCartierLogCochain
import MumfordUpstream.ScalarThroughSubcomplex
import MumfordUpstream.AdditiveHolomorphicConstantScalar

/-! Multiplication by a constant complex scalar preserves the analytic
logarithmic complex and commutes with restriction to its complement. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.NativeHolomorphicSheafPullback MumfordUpstream.SheafStalkwiseSubcomplex
open MumfordUpstream.ComplexCochainScalar
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev T (X : Over complexBase) := schemeComplexPointsFunctor.obj X
private abbrev R (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.analyticHolomorphicStructureSheaf X
private abbrev G (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := SheafOfModules.toSheaf.{0} (R X)
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) [IsOpenImmersion j.left]

private abbrev P := TopCat.Sheaf.pushforward Ab (schemeComplexPointsFunctor.map j)
local instance logScalarPushAdd : (P j).Additive := ⟨by intros; rfl⟩

def analyticOpenHolomorphicScalar (s : ℂ) : analyticOpenHolomorphicCochains j ⟶ analyticOpenHolomorphicCochains j :=
  ((P j).mapHomologicalComplex (.up ℕ)).map
    (additiveHolomorphicCochainScalar (E := E U) (M := schemeComplexPoints U) s)

variable {D : Scheme.{0}} (i : D ⟶ Y.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hDis : ∀ x : D, i x ∉ j.left.opensRange)

private abbrev M (q : ℕ) := (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).obj (cartierLogModule Y i q hI)
private abbrev N (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q
private abbrev m := analyticCartierLogOrdinaryTermMap j i hI hDis
private abbrev Pm := ModulePushforwardSquare.analyticHolomorphicModulePushforward j
private abbrev k (q : ℕ) := analyticCartierLogComplementMap j i q hI hDis

def analyticCartierLogScalarTerm (q : ℕ) (s : ℂ) :
    analyticCartierLogAdditiveTerm i hI q ⟶ analyticCartierLogAdditiveTerm i hI q :=
  (G Y).map (analyticModuleConstantScalar Y (M i hI q) s)

theorem analyticCartierLogScalarTerm_comp (q : ℕ) (s : ℂ) :
    analyticCartierLogScalarTerm i hI q s ≫ m j i hI hDis q =
      m j i hI hDis q ≫ (analyticOpenHolomorphicScalar j s).f q := by
  let a := analyticModuleConstantScalar Y (M i hI q) s
  let b := analyticModuleConstantScalar U (N (U := U) q) s
  let J := ModuleForget.holomorphicModuleSheafForgetIso (E U) (schemeComplexPoints U) q
  let γ := (P j).map J.hom
  let K := k j i hI hDis q
  have h₀ : a ≫ K = K ≫ (Pm j).map b :=
    (analyticModuleConstantScalar_naturality Y K s).trans
      (congrArg (K ≫ ·) (analyticModuleConstantScalar_pushforward j (N (U := U) q) s))
  have h₁ : (G Y).map ((Pm j).map b) ≫ γ = γ ≫ (analyticOpenHolomorphicScalar j s).f q := by
    have h := analyticHolomorphicModuleScalar_forget U q s
    exact ((P j).map_comp ((G U).map b) J.hom).symm.trans
      ((congrArg (P j).map h).trans ((P j).map_comp _ _))
  change (G Y).map a ≫ (G Y).map K ≫ γ = ((G Y).map K ≫ γ) ≫ (analyticOpenHolomorphicScalar j s).f q
  rw [← Category.assoc,← (G Y).map_comp,h₀,(G Y).map_comp,Category.assoc,h₁,Category.assoc]

private abbrev stalk (x : T Y) := TopCat.Sheaf.forget Ab (T Y) ⋙ TopCat.Presheaf.stalkFunctor Ab x

variable [∀ n, Mono (m j i hI hDis n)]
  (hd : ∀ (n : ℕ) (x : T Y) (a : (stalk x).obj (analyticCartierLogAdditiveTerm i hI n)),
    ∃ b : (stalk x).obj (analyticCartierLogAdditiveTerm i hI (n+1)),
      (stalk x).map (m j i hI hDis (n+1)) b =
        (stalk x).map (m j i hI hDis n ≫ (analyticOpenHolomorphicCochains j).d n (n+1)) a)

private abbrev I := analyticCartierLogCochainInclusion j i hI hDis hd
local instance logScalarCochainMono (q : ℕ) : Mono ((I j i hI hDis hd).f q) :=
  inferInstanceAs (Mono (m j i hI hDis q))

def analyticCartierLogScalar (s : ℂ) :
    analyticCartierLogCochain j i hI hDis hd ⟶ analyticCartierLogCochain j i hI hDis hd :=
  subcomplexScalar (I j i hI hDis hd) (analyticOpenHolomorphicScalar j s) (fun q => analyticCartierLogScalarTerm i hI q s)
    (fun q => analyticCartierLogScalarTerm_comp j i hI hDis q s)

theorem analyticCartierLogScalar_inclusion (s : ℂ) :
    analyticCartierLogScalar j i hI hDis hd s ≫ I j i hI hDis hd =
      I j i hI hDis hd ≫ analyticOpenHolomorphicScalar j s :=
  subcomplexScalar_comm _ _ _ _

#print axioms analyticCartierLogScalarTerm_comp
#print axioms analyticCartierLogScalar_inclusion

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
