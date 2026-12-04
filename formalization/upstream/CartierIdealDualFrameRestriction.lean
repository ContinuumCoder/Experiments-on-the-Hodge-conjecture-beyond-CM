import MumfordUpstream.CartierIdealDualFrame

/-! On actual affine overlaps, the dual Cartier frame has exactly the
inverse transition unit of the equation in the structure sheaf. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Affine.OpenPrincipalIdealModule.BundleCycles
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local instance idealFrameRestrictionRing (X : Scheme.{0}) :
    ∀ U, IsMulCommutative (X.ringCatSheaf.obj.obj U) := fun U => by
  change IsMulCommutative (X.presheaf.obj U)
  exact IsMulCommutative.of_comm mul_comm

private abbrev R {X : Scheme.{0}} (U : X.Opens) := X.ringCatSheaf.obj.obj (op U)
private abbrev L {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) :=
  M.over U ⟶ SheafOfModules.unit (X.ringCatSheaf.over U)
private abbrev ev {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) :=
  Evaluation.SheafOfModules.evalSection X.ringCatSheaf M U

local instance idealFrameRestrictionDualModule {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) :
    Module (R U) (L M U) :=
  Dual.SheafOfModules.dualSectionsModule X.ringCatSheaf M U

variable {X E : Scheme.{0}} (c : E ⟶ X) [QuasiCompact c]

private abbrev I := SchemeIdealModule.BundleCycles.schemeIdealModule c

omit [QuasiCompact c] in
private theorem affineIdealSection_spans (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (y : (I c).val.obj (op U.1)) :
    ∃ a : R U.1, a • (show (I c).val.obj (op U.1) from affineOpenPrincipalIdealSection c U t hI) = y := by
  let s : (I c).val.obj (op U.1) := affineOpenPrincipalIdealSection c U t hI
  let f := IdealModule.BundleCycles.schemeIdealModuleSectionLinear c U.1
  have hs : f s = t := (IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply c U.1 s).trans
    (affineOpenPrincipalIdealSection_image c U t hI)
  have hy := IdealModule.BundleCycles.schemeIdealModuleSectionLinear_mem c U.1 y
  rw [hI] at hy
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy
  refine ⟨a, (IdealModule.BundleCycles.schemeIdealModuleSectionLinear_injective c U.1) ?_⟩
  change f (a • s) = f y
  rw [map_smul, hs]
  exact ha

private theorem affineIdealDualEval_injective (U : X.affineOpens) (t : Γ(X,U.1))
    (hI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t) :
    Function.Injective (fun p : L (I c) U.1 =>
      ev (I c) U.1 p (affineOpenPrincipalIdealSection c U t hI)) := by
  let M := I c
  let s : M.val.obj (op U.1) := affineOpenPrincipalIdealSection c U t hI
  let e := Invertible.Scheme.Modules.overTrivializationOfRestrictIso M U.1
    (affineOpenPrincipalIdealModuleIso c U t hI ht)
  obtain ⟨y, hy⟩ := (InvertibleEvaluation.SheafOfModules.bijective_evalSection_iso
    X.ringCatSheaf M U.1 e).surjective (1 : R U.1)
  obtain ⟨a, rfl⟩ := affineIdealSection_spans c U t hI y
  have H : a * ev M U.1 e.hom s = 1 := (Evaluation.SheafOfModules.evalSection_smul_right
    X.ringCatSheaf M U.1 e.hom a s).symm.trans hy
  let D := Dual.SheafOfModules.dualUnitSectionsEquiv X.ringCatSheaf U.1
  intro p q h
  have hp := InvertibleEvaluation.SheafOfModules.evalSection_factor X.ringCatSheaf M U.1 e p s
  have hq := InvertibleEvaluation.SheafOfModules.evalSection_factor X.ringCatSheaf M U.1 e q s
  have he : D (e.inv ≫ p) * ev M U.1 e.hom s = D (e.inv ≫ q) * ev M U.1 e.hom s :=
    hp.symm.trans (h.trans hq)
  have he' := congrArg (· * a) he
  change D (e.inv ≫ p) * ev M U.1 e.hom s * a = D (e.inv ≫ q) * ev M U.1 e.hom s * a at he'
  rw [mul_assoc, mul_assoc, mul_comm' (ev M U.1 e.hom s) a, H, mul_one, mul_one] at he'
  exact (cancel_epi e.inv).mp (D.injective he')

/-- Restriction of the actual normalized Cartier dual across an
affine overlap is determined by the unit in the actual equations. -/
theorem affineCartierNormalizedDual_restrict (U V : X.affineOpens) (hVU : V.1 ≤ U.1)
    (t : Γ(X,U.1)) (s : Γ(X,V.1)) (u : (R V.1)ˣ)
    (htI : RingHom.ker (c.app U.1).hom = Ideal.span {t}) (ht : IsRegular t)
    (hsI : RingHom.ker (c.app V.1).hom = Ideal.span {s}) (hs : IsRegular s)
    (h : X.presheaf.map (homOfLE hVU).op t = (show Γ(X,V.1) from (u : R V.1)) * s) :
    Dual.SheafOfModules.dualRestrict X.ringCatSheaf (I c) (homOfLE hVU).op
      (affineCartierNormalizedDual c U t htI ht) =
    (u⁻¹ : (R V.1)ˣ).val • affineCartierNormalizedDual c V s hsI hs := by
  let f := (homOfLE hVU).op
  let a : (I c).val.obj (op U.1) := affineOpenPrincipalIdealSection c U t htI
  let b : (I c).val.obj (op V.1) := affineOpenPrincipalIdealSection c V s hsI
  let p := affineCartierNormalizedDual c U t htI ht
  let q := affineCartierNormalizedDual c V s hsI hs
  let r := Dual.SheafOfModules.dualRestrict X.ringCatSheaf (I c) f p
  have ha : ev (I c) U.1 p a = 1 := affineCartierNormalizedDual_evaluation c U t htI ht
  have hb : ev (I c) V.1 q b = 1 := affineCartierNormalizedDual_evaluation c V s hsI hs
  have hr : ev (I c) V.1 r ((I c).val.map f a) = 1 := by
    have hn := Evaluation.SheafOfModules.evalSection_naturality X.ringCatSheaf (I c) f p a
    change ev (I c) V.1 r ((I c).val.map f a) = X.ringCatSheaf.obj.map f (ev (I c) U.1 p a) at hn
    rw [hn, ha, map_one]
  have hgen : (I c).val.map f a = (u : R V.1) • b := by
    apply IdealModule.BundleCycles.schemeIdealModuleSectionLinear_injective c V.1
    let g := IdealModule.BundleCycles.schemeIdealModuleSectionLinear c V.1
    have H₁ : g ((I c).val.map f a) = X.presheaf.map f t := by
      have hnat := PresheafOfModules.naturality_apply
        (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c).val f a
      change (SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c).app V.1 ((I c).val.map f a) =
        X.presheaf.map f ((SchemeIdealModule.BundleCycles.schemeIdealModuleInclusion c).app U.1 a) at hnat
      exact (IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply c V.1 _).trans
        (hnat.trans (congrArg (X.presheaf.map f) (affineOpenPrincipalIdealSection_image c U t htI)))
    let u₀ : Γ(X,V.1) := (u : R V.1)
    let b₀ : Γ(I c,V.1) := b
    have H₂ : g b₀ = s := (IdealModule.BundleCycles.schemeIdealModuleSectionLinear_apply c V.1 b₀).trans
      (affineOpenPrincipalIdealSection_image c V s hsI)
    change g ((I c).val.map f a) = g (u₀ • b₀)
    rw [H₁, map_smul, H₂]
    exact h
  apply affineIdealDualEval_injective c V s hsI hs
  change ev (I c) V.1 r b = ev (I c) V.1 ((u⁻¹ : (R V.1)ˣ).val • q) b
  have hleft : ev (I c) V.1 r ((u : R V.1) • b) =
      (u : R V.1) * ev (I c) V.1 r b :=
    Evaluation.SheafOfModules.evalSection_smul_right X.ringCatSheaf (I c) V.1 r (u : R V.1) b
  rw [← hgen, hr] at hleft
  have hright : ev (I c) V.1 ((u⁻¹ : (R V.1)ˣ).val • q) b =
      (u⁻¹ : (R V.1)ˣ).val * ev (I c) V.1 q b :=
    Evaluation.SheafOfModules.evalSection_smul_left X.ringCatSheaf (I c) V.1 q _ b
  rw [hright, hb, mul_one]
  calc
    ev (I c) V.1 r b = (u⁻¹ : (R V.1)ˣ).val * ((u : R V.1) * ev (I c) V.1 r b) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (u⁻¹ : (R V.1)ˣ).val := by rw [← hleft, mul_one]

#print axioms affineCartierNormalizedDual_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
