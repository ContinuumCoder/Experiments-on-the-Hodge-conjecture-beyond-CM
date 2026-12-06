import MumfordUpstream.CartierDoublePoleRegularComparison
import MumfordUpstream.CartierRelaxedComplementIso
import MumfordUpstream.AlgebraicExteriorOpenPushforward
import MumfordUpstream.ModuleOpenRestrictionBasics

/-! Ordinary and relaxed pole restrictions agree with the genuine
exterior restriction on their common regular section. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory MonoidalCategory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6500

local instance poleRegularMapsMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X
local instance poleRegularMapsSymmetric (X : Scheme.{0}) : SymmetricCategory X.Modules :=
  Monoidal.Scheme.Modules.symmetricCategory X

private abbrev I {X D : Scheme.{0}} (c : D ⟶ X) := SchemeIdealModule.BundleCycles.schemeIdealModule c
private abbrev P {X D : Scheme.{0}} (c : D ⟶ X) := Dual.Scheme.Modules.dualObj (I c)
private abbrev s {X D : Scheme.{0}} (c : D ⟶ X) :=
  dualSectionOfHom (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c)
private abbrev H {X D : Scheme.{0}} (c : D ⟶ X) := Invertible.Scheme.Modules.IsInvertible (I c)

theorem ordinaryDoublePoleAlgebraicComplementMap_comp_regular (Z : Over complexBase)
    {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c] (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)
    (hC : H c) (q : ℕ) :
    tensorDoubleWithSection (s c) (exteriorModuleSheaf Z q) ≫
      ordinaryDoublePoleAlgebraicComplementMap Z c V hV hC q =
    exteriorModuleSheafToPushforward (cartierComplementInclusion Z V) q := by
  let T := exteriorModuleSheaf Z q
  let R := Scheme.Modules.restrictFunctor V.ι
  let a := Scheme.Modules.restrictAdjunction V.ι
  let e := ordinaryDoublePoleComplementIso Z c V hV hC q
  let e₀ := Exterior.OpenSheaf.exteriorOpenSheafIso (cartierComplementInclusion Z V) q
  let v := tensorDoubleWithSection (s c) T
  rw [← exteriorModuleSheafToPushforward_eq_openAdjunct]
  change v ≫ a.homEquiv _ _ e.hom = a.homEquiv _ _ e₀.hom
  rw [← a.homEquiv_naturality_left]
  apply congrArg (a.homEquiv _ _)
  change R.map v ≫ (restrictDoubleTensorFrame V.ι T (P c)
    (cartierPoleComplementFrameIso Z c V hV hC)).hom ≫ e₀.hom = _
  rw [← Category.assoc,restrictDoubleTensorFrame_comp_regular,Category.id_comp]

theorem relaxedDoubleComplementMap_comp_regular (Z : Over complexBase) (E G : Z.left.IdealSheafData)
    (V : Z.left.Opens) (hE : ∀ x : E.subscheme, E.subschemeι x ∉ V)
    (hG : ∀ x : G.subscheme, G.subschemeι x ∉ V)
    (he : H E.subschemeι) (hg : H G.subschemeι) (q : ℕ) :
    regularToCartierLogModule Z E.subschemeι q he ≫
      tensorDoubleWithSection (s G.subschemeι) (cartierLogModule Z E.subschemeι q he) ≫
      relaxedDoubleComplementMap Z E G V hE hG he hg q =
    exteriorModuleSheafToPushforward (cartierComplementInclusion Z V) q := by
  let L := cartierLogModule Z E.subschemeι q he
  let R := Scheme.Modules.restrictFunctor V.ι
  let a := Scheme.Modules.restrictAdjunction V.ι
  let e := relaxedDoubleComplementIso Z E G V hE hG he hg q
  let r := regularToCartierLogModule Z E.subschemeι q he
  let v := tensorDoubleWithSection (s G.subschemeι) L
  let j := cartierComplementInclusion Z V
  let e₀ := Exterior.OpenSheaf.exteriorOpenSheafIso j q
  let E₀ := restrictDoubleTensorFrame V.ι L (P G.subschemeι)
    (cartierPoleComplementFrameIso Z G.subschemeι V hG hg)
  have hE' : ∀ x : E.subscheme, E.subschemeι x ∉ j.left.opensRange := by
    intro x hx
    change E.subschemeι x ∈ V.ι.opensRange at hx
    rw [Scheme.Opens.opensRange_ι] at hx
    exact hE x hx
  let : IsIso (R.map r) := regularToCartierLogModule_restrict_isIso Z E.subschemeι j.left q he hE'
  rw [← exteriorModuleSheafToPushforward_eq_openAdjunct]
  change r ≫ v ≫ a.homEquiv _ _ e.hom = a.homEquiv _ _ e₀.hom
  rw [← a.homEquiv_naturality_left,← a.homEquiv_naturality_left]
  apply congrArg (a.homEquiv _ _)
  change R.map r ≫ R.map v ≫ E₀.hom ≫ inv (R.map r) ≫ e₀.hom = _
  rw [← Category.assoc (R.map v),restrictDoubleTensorFrame_comp_regular,Category.id_comp,
    IsIso.hom_inv_id_assoc]

theorem regularDoublePoleInsertion_restrict_isIso (Z : Over complexBase)
    {D : Scheme.{0}} (c : D ⟶ Z.left) [QuasiCompact c] (V : Z.left.Opens) (hV : ∀ x : D, c x ∉ V)
    (hC : H c) (M : Z.left.Modules) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map (tensorDoubleWithSection (s c) M)) := by
  let m := (Scheme.Modules.restrictFunctor V.ι).map (tensorDoubleWithSection (s c) M)
  let e := restrictDoubleTensorFrame V.ι M (P c) (cartierPoleComplementFrameIso Z c V hV hC)
  have h : m = e.inv := (cancel_mono e.hom).mp <|
    (restrictDoubleTensorFrame_comp_regular Z c V hV hC M).trans e.inv_hom_id.symm
  change IsIso m
  rw [h]
  infer_instance

theorem moduleMapToOpen_ext_of_precomp {X : Scheme.{0}} (V : X.Opens)
    {A B : X.Modules} {T : V.toScheme.Modules} (s : A ⟶ B)
    (a b : B ⟶ (Scheme.Modules.pushforward V.ι).obj T)
    [IsIso ((Scheme.Modules.restrictFunctor V.ι).map s)] (h : s ≫ a = s ≫ b) : a = b := by
  let adj := Scheme.Modules.restrictAdjunction V.ι
  apply (adj.homEquiv B T).symm.injective
  apply (cancel_epi ((Scheme.Modules.restrictFunctor V.ι).map s)).mp
  rw [← adj.homEquiv_naturality_left_symm,← adj.homEquiv_naturality_left_symm,h]

#print axioms ordinaryDoublePoleAlgebraicComplementMap_comp_regular
#print axioms relaxedDoubleComplementMap_comp_regular
#print axioms regularDoublePoleInsertion_restrict_isIso
#print axioms moduleMapToOpen_ext_of_precomp

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
