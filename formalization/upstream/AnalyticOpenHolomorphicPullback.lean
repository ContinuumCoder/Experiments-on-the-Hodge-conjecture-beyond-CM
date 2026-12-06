import MumfordUpstream.AnalyticCartierCochainSections
import MumfordUpstream.AnalyticPushforwardComposition
import MumfordUpstream.AnalyticImageOpenForms

/-! Further pullback on the genuine complement gives a morphism of the
ordinary analytic pushed-forward holomorphic complexes. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open MumfordUpstream.NativeHolomorphicExteriorPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

variable {W V Y : Over complexBase} [IsIntegral W.left] [Smooth W.hom]
  [IsIntegral V.left] [Smooth V.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (u : W ⟶ V) (j : V ⟶ Y) [IsOpenImmersion u.left] [IsOpenImmersion j.left]

local instance chartPullbackCompositionOpen : IsOpenImmersion (u ≫ j).left :=
  inferInstanceAs (IsOpenImmersion (u.left ≫ j.left))

private abbrev J := ModulePushforwardSquare.analyticHolomorphicModulePushforward j
private abbrev P {X : Over complexBase} (k : X ⟶ Y) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} (schemeComplexPointsFunctor.map k)
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  RegularSmoothness.NativeModel X
private abbrev b (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (n : ℕ) :=
  ModuleForget.holomorphicModuleSheafForgetIso (E X) (schemeComplexPoints X) n

def analyticOpenHolomorphicPullbackRawTerm (n : ℕ) :=
  (SheafOfModules.toSheaf.{0} (StructureMorphism.analyticHolomorphicStructureSheaf Y)).map
    ((J j).map (holomorphicExteriorToPushforward u n) ≫
      (analyticHolomorphicModulePushforwardCompIso u j).hom.app
        (AnalytifiedForm.analyticHolomorphicFormModuleSheaf W n))

private abbrev rawTerm (n : ℕ) := analyticOpenHolomorphicPullbackRawTerm u j n

private def term (n : ℕ) :
    (analyticOpenHolomorphicCochains j).X n ⟶ (analyticOpenHolomorphicCochains (u ≫ j)).X n :=
  (P j).map (b V n).inv ≫
    rawTerm u j n ≫ (P (u ≫ j)).map (b W n).hom

private theorem rawTerm_apply (S : Opens (schemeComplexPoints Y)) (n : ℕ)
    (w : DeRhamComplex.forms (E V) (preimageOpen j S) n) :
    (rawTerm u j n).hom.app (op S) w =
      HolomorphicPullback.pullback (analyticOpenRestriction u (preimageOpen j S))
        (analyticOpenRestriction_contMDiff u (preimageOpen j S)) n w := rfl

private theorem sectionReadoutInv {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    (S : Opens (schemeComplexPoints X)) (n : ℕ) (w : DeRhamComplex.forms (E X) S n) :
    (b X n).inv.hom.app (op S)
      ((SheafSections.holomorphicSheafSectionIso (E X) (schemeComplexPoints X) S n).hom w) = w := by
  let e := b X n
  have h := ModuleForget.holomorphicModuleSheafForgetIso_apply
    (E X) (schemeComplexPoints X) S n w
  let c := e.hom.hom.app (op S)
  let d := e.inv.hom.app (op S)
  have hCd : c ≫ d = 𝟙 _ := congrArg (fun z => z.hom.app (op S)) e.hom_inv_id
  have hInv : d (c w) = w := ConcreteCategory.congr_hom (C := AddCommGrpCat.{0}) hCd w
  exact (congrArg d h.symm).trans hInv

set_option maxHeartbeats 3200000 in
theorem analyticOpenHolomorphicPullback_term_apply (S : Opens (schemeComplexPoints Y)) (n : ℕ)
    (w : DeRhamComplex.forms (E V) (preimageOpen j S) n) :
    let k := SheafSections.holomorphicSheafSectionIso (E V) (schemeComplexPoints V) (preimageOpen j S) n
    let l := SheafSections.holomorphicSheafSectionIso (E W) (schemeComplexPoints W) (preimageOpen (u ≫ j) S) n
    (term u j n).hom.app (op S) (k.hom w) =
      l.hom (show DeRhamComplex.forms (E W) (preimageOpen (u ≫ j) S) n from
        (rawTerm u j n).hom.app (op S) w) := by
  intro k l
  let h₀ := (b V n).inv.hom.app (op (preimageOpen j S))
  let h₁ := (rawTerm u j n).hom.app (op S)
  let h₂ := (b W n).hom.hom.app (op (preimageOpen (u ≫ j) S))
  let z : DeRhamComplex.forms (E W) (preimageOpen (u ≫ j) S) n := h₁ w
  calc
    _ = h₂ (h₁ (h₀ (k.hom w))) := rfl
    _ = h₂ (h₁ w) := congrArg (fun x => h₂ (h₁ x)) (sectionReadoutInv (preimageOpen j S) n w)
    _ = _ := ModuleForget.holomorphicModuleSheafForgetIso_apply
      (E W) (schemeComplexPoints W) (preimageOpen (u ≫ j) S) n z

/-- Pullback along the actual map of complement opens, using the
unchanged differential of native holomorphic forms. -/
def analyticOpenHolomorphicPullback :
    analyticOpenHolomorphicCochains j ⟶ analyticOpenHolomorphicCochains (u ≫ j) where
  f n := term u j n
  comm' r s h := by
    have hs : s = r + 1 := h.symm
    subst s
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro a
    let S := U.unop
    let k := SheafSections.holomorphicSheafSectionIso (E V) (schemeComplexPoints V) (preimageOpen j S) r
    obtain ⟨w,rfl⟩ := (ConcreteCategory.bijective_of_isIso k.hom).2 a
    change ((analyticOpenHolomorphicCochains (u ≫ j)).d r (r+1)).hom.app (op S)
        ((term u j r).hom.app (op S) (k.hom w)) =
      (term u j (r+1)).hom.app (op S)
        (((analyticOpenHolomorphicCochains j).d r (r+1)).hom.app (op S) (k.hom w))
    rw [analyticOpenHolomorphicPullback_term_apply, analyticOpenHolomorphicCochains_d_apply,
      analyticOpenHolomorphicCochains_d_apply, analyticOpenHolomorphicPullback_term_apply,
      rawTerm_apply, rawTerm_apply]
    exact congrArg _ (HolomorphicPullback.pullback_differential
      (analyticOpenRestriction u (preimageOpen j S)) (analyticOpenRestriction_contMDiff u (preimageOpen j S)) r w)

#print axioms analyticOpenHolomorphicPullback

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf

