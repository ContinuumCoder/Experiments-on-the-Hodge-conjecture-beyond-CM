import MumfordUpstream.AlgebraicStructuralPoleTopReadout

/-! A change of analytic target convention can be made before
specializing the structural pole calculation. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

local instance structuralPoleDegreeMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

private abbrev P {X D : Scheme.{0}} (c : D ⟶ X) :=
  Dual.Scheme.Modules.dualObj (SchemeIdealModule.BundleCycles.schemeIdealModule c)
private abbrev Q {X D : Scheme.{0}} (a : X ⟶ complexBase) (c : D ⟶ X) (q : ℕ) :=
  exteriorModuleSheaf (Over.mk a) q ⊗ (P c ⊗ P c)
private abbrev B := AddCommGrpCat.{0}
private abbrev G (X : Scheme.{0}) := SheafOfModules.toSheaf X.ringCatSheaf
private abbrev F {X Z : Scheme.{0}} (j : X ⟶ Z) := TopCat.Sheaf.pushforward B j.base

theorem structuralPoleTopReadout_to_analyticDegree {X Z D U : Scheme.{0}} (j : U ⟶ Z) [IsOpenImmersion j]
    {a b : X ⟶ complexBase} {y z : U ⟶ complexBase}
    (hX : a = b) (hY : y = z) (c : D ⟶ X) [QuasiCompact c]
    (V : X.Opens) (hV : ∀ x : D, c x ∉ V)
    (hc : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c))
    (p : Over.mk y ⟶ Over.mk (V.ι ≫ a)) (p' : Over.mk z ⟶ Over.mk (V.ι ≫ b))
    (hP : p.left = p'.left) (q : ℕ)
    {M : Z.Modules} (r : M.restrict j ⟶ exteriorModuleSheaf (Over.mk y) q)
    {f : M ⟶ (Scheme.Modules.pushforward j).obj (exteriorModuleSheaf (Over.mk y) q)}
    {k : M ⟶ (Scheme.Modules.pushforward j).obj (exteriorModuleSheaf (Over.mk z) q)}
    (hk : k = modulePushforwardComposite j f (exteriorStructureChange hY q))
    (hf : f = (Scheme.Modules.restrictAdjunction j).homEquiv _ _ r)
    {L : U.toTopCat.Sheaf B} {K : Z.toTopCat.Sheaf B}
    (m : (G Z).obj M ⟶ K) (o : (G U).obj (exteriorModuleSheaf (Over.mk z) q) ⟶ L)
    (t : (F j).obj L ⟶ K) (e : K.obj.obj (op ⊤) → L.obj.obj (op ⊤))
    (ht : ∀ w : L.obj.obj (op ⊤), e (t.hom.app (op ⊤) w) = w)
    (hm : m = exteriorOpenModuleReadout j k o t)
    {A : Type*} (e' : K.obj.obj (op ⊤) → A) (χ : L.obj.obj (op ⊤) → A)
    (he : ∀ s, e' s = χ (e s))
    (u : Γ(M,⊤)) (s : Γ(Q a c q,⊤)) (s' : Γ(Q b c q,⊤)) (hst : HEq s s')
    (hr : r.app ⊤ (M.val.map (homOfLE le_top).op u) =
      (exteriorModuleSheafToPushforward p q).app ⊤
        (ordinaryDoublePoleGlobalAlgebraic (Over.mk a) c V hV hc q s))
    {T : Type*} (v : Γ(exteriorModuleSheaf (Over.mk z) q,⊤) → T) (g : T → L.obj.obj (op ⊤))
    (ho : ∀ w, o.hom.app (op ⊤) w = g (v w)) (w : T)
    (hw : v ((exteriorModuleSheafToPushforward p' q).app ⊤
        (ordinaryDoublePoleGlobalAlgebraic (Over.mk b) c V hV hc q s')) = w) :
    e' (additiveSheafTopSectionValue m u) = χ (g w) := by
  let h := structuralPoleTopReadout j hX hY c V hV hc p p' hP q r hk hf m o t e ht hm u s s' hst hr v g ho w hw
  exact (he _).trans (congrArg χ h)

#print axioms structuralPoleTopReadout_to_analyticDegree

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
