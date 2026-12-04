import MumfordUpstream.RationalOpenCochainComparison
import Mumford.CurveDerivedPushforward

/-! Rational global sections of a termwise flasque bounded-below
resolution compute its derived global sections. -/

namespace MumfordUpstream.RationalFlasqueGlobalSections

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.RationalOpenCochainComparison
open OAI.AlgebraicTopology OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) R).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _

/-- Evaluating the degreewise sections over an open preserves
quasi-isomorphisms between bounded-below flasque rational complexes. -/
theorem sections_quasiIso_of_flasque {X : TopCat.{0}} (U : Opens X)
    {K L : CochainComplex (RationalSheaves X) ℤ} (w : K ⟶ L) (a b : ℤ)
    [QuasiIso w] [K.IsStrictlyGE a] [L.IsStrictlyGE b]
    (hK : ∀ n, (K.X n).IsFlasque) (hL : ∀ n, (L.X n).IsFlasque) :
    QuasiIso (((rationalSheafSections U).mapHomologicalComplex (.up ℤ)).map w) := by
  let F := rationalSheafForget X
  let P : CochainComplex (X.Sheaf Ab) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj K
  let Q : CochainComplex (X.Sheaf Ab) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj L
  let w' := (F.mapHomologicalComplex (.up ℤ)).map w
  let : QuasiIso w' := HomologicalComplex.quasiIso_map_of_preservesHomology w F
  let : P.IsStrictlyGE a := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj K) a)
  let : Q.IsStrictlyGE b := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj L) b)
  have hP (n : ℤ) : (P.X n).IsFlasque := by
    let := hK n
    exact rationalSheafForget_isFlasque (K.X n)
  have hQ (n : ℤ) : (Q.X n).IsFlasque := by
    let := hL n
    exact rationalSheafForget_isFlasque (L.X n)
  let E₀ := (rationalSheafSections U).mapHomologicalComplex (.up ℤ)
  let E₁ := (additiveSheafSections U).mapHomologicalComplex (.up ℤ)
  let G := (rationalForget).mapHomologicalComplex (.up ℤ)
  let e := NatIso.mapHomologicalComplex (rationalSheafForgetSectionsIso U).symm (.up ℤ)
  have he : Arrow.mk (G.map (E₀.map w)) ≅ Arrow.mk (E₁.map w') :=
    Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality w).symm
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ rationalForget).mp
  exact (quasiIso_iff_of_arrow_mk_iso _ _ he).mpr
    (Support.FlasqueComparison.TopCat.Sheaf.supportEvaluation_map_quasiIso_of_flasque X U w' a b hP hQ)

/-- The original rational derived-sections unit is an isomorphism on
bounded-below complexes of flasque sheaves. -/
theorem globalSectionsUnit_isIso_of_flasque {X : TopCat.{0}} (K : CochainComplex.Plus (RationalSheaves X))
    (a : ℤ) [K.obj.IsStrictlyGE a] (hK : ∀ n, (K.obj.X n).IsFlasque) :
    IsIso ((Γ X).rightDerivedFunctorPlusUnit.app K) := by
  let E := Γ X
  obtain ⟨L,hL,w,hw⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  let : L.obj.IsStrictlyGE a := hL
  let J := (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj L
  let : J.obj.IsStrictlyGE a := inferInstanceAs
    (CochainComplex.IsStrictlyGE (((InjectiveObject.ι (RationalSheaves X)).mapHomologicalComplex (.up ℤ)).obj L.obj) a)
  let : QuasiIso w.hom := hw
  have hJ (n : ℤ) : (J.obj.X n).IsFlasque := by
    let : Injective (J.obj.X n) := (L.obj.X n).property
    exact injective_isFlasque _
  let F := (rationalSheafSections (⊤ : Opens X)).mapHomologicalComplex (.up ℤ)
  have hW : QuasiIso (F.map w.hom) := sections_quasiIso_of_flasque ⊤ w.hom a a hK hJ
  let e := NatIso.mapHomologicalComplex (show E ≅ rationalSheafSections (⊤ : Opens X) from
    rationalGlobalSections_topIso X) (.up ℤ)
  have z : Arrow.mk (E.mapCochainComplexPlus.map w).hom ≅ Arrow.mk (F.map w.hom) :=
    Arrow.isoMk (e.app K.obj) (e.app J.obj) (e.hom.naturality w.hom).symm
  have hwΓ : QuasiIso (E.mapCochainComplexPlus.map w).hom := (quasiIso_iff_of_arrow_mk_iso _ _ z).mpr hW
  let p := DerivedCategory.Plus.Q (C := RationalSheaves X)
  let q := DerivedCategory.Plus.Q (C := R)
  let : IsIso (p.map w) := Localization.inverts p (CochainComplex.Plus.quasiIso _) w hw
  let : IsIso (q.map (E.mapCochainComplexPlus.map w)) := Localization.inverts q
    (CochainComplex.Plus.quasiIso _) (E.mapCochainComplexPlus.map w) hwΓ
  let : IsIso (E.rightDerivedFunctorPlusUnit.app J) := inferInstance
  have he := E.rightDerivedFunctorPlusUnit.naturality w
  change q.map (E.mapCochainComplexPlus.map w) ≫ E.rightDerivedFunctorPlusUnit.app J =
    E.rightDerivedFunctorPlusUnit.app K ≫ E.rightDerivedFunctorPlus.map (p.map w) at he
  have : IsIso (E.rightDerivedFunctorPlusUnit.app K ≫ E.rightDerivedFunctorPlus.map (p.map w)) := by
    rw [← he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (E.rightDerivedFunctorPlus.map (p.map w))

#print axioms sections_quasiIso_of_flasque
#print axioms globalSectionsUnit_isIso_of_flasque

end
end MumfordUpstream.RationalFlasqueGlobalSections
