import MumfordUpstream.DerivedExactCohomologyFunctor
import OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafCohomology

/-! Hypercohomology of a complex of complex-vector-space sheaves agrees
with its hypercohomology after forgetting scalars. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev UC : C ⥤ Ab := forget₂ _ _
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev S (X : TopCat.{0}) := Sheaf (J X) C
private abbrev T (X : TopCat.{0}) := Sheaf (J X) Ab
private abbrev F (X : TopCat.{0}) : S X ⥤ C := Sheaf.Γ (J X) C
private abbrev G (X : TopCat.{0}) : T X ⥤ Ab := Sheaf.Γ (J X) Ab

private abbrev U₁ := Coefficients.Projective.restrictComplexSheaf
private abbrev U₂ := IntegerCoefficients.Projective.integerSheafForget

abbrev complexSheafUnderlying (X : TopCat.{0}) : S X ⥤ T X :=
  U₁ X ⋙ U₂ X

variable (X : TopCat.{0})

local instance : HasDerivedCategory.{1} (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (T X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance : (F X).Additive := (constantSheafΓAdj (J X) C).right_adjoint_additive
local instance : (G X).Additive := (constantSheafΓAdj (J X) Ab).right_adjoint_additive
instance complexSheafUnderlying_additive : (complexSheafUnderlying X).Additive := ⟨by intros; rfl⟩
local instance : (U₂ X).IsEquivalence := IntegerCoefficients.Projective.integerSheafForget_isEquivalence X
instance complexSheafUnderlying_preservesInjectiveObjects :
    (complexSheafUnderlying X).PreservesInjectiveObjects := by
  let : (U₁ X).PreservesInjectiveObjects := Coefficients.Projective.restrictComplexSheaf_preservesInjectives X
  let : (U₂ X).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_isEquivalence
  exact Functor.preservesInjectiveObjects_comp (U₁ X) (U₂ X)
instance complexSheafUnderlying_preservesFiniteLimits : PreservesFiniteLimits (complexSheafUnderlying X) := by
  let : PreservesFiniteLimits (U₁ X) := Coefficients.Projective.restrictComplexSheaf_preservesFiniteLimits X
  change PreservesFiniteLimits (U₁ X ⋙ U₂ X)
  infer_instance
instance complexSheafUnderlying_preservesFiniteColimits : PreservesFiniteColimits (complexSheafUnderlying X) := by
  let : PreservesFiniteColimits (U₁ X) := Coefficients.Projective.restrictComplexSheaf_preservesFiniteColimits X
  change PreservesFiniteColimits (U₁ X ⋙ U₂ X)
  infer_instance

def forgetSectionsIso : F X ⋙ UC ≅ complexSheafUnderlying X ⋙ G X := by
  let htop : IsTerminal (⊤ : Opens X) := isTerminalTop
  let eqF := Sheaf.ΓNatIsoSheafSections (J X) C htop
  let eqG := Sheaf.ΓNatIsoSheafSections (J X) Ab htop
  let u := complexSheafUnderlying X
  let E : (sheafSections (J X) C).obj (op ⊤) ⋙ UC ≅ u ⋙ (sheafSections (J X) Ab).obj (op ⊤) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  let b : u ⋙ (sheafSections (J X) Ab).obj (op ⊤) ≅ u ⋙ G X :=
    Functor.isoWhiskerLeft u eqG.symm
  exact (Functor.isoWhiskerRight eqF UC).trans (E.trans b)

def forgetDerivedSectionsIso :
    (F X).rightDerivedFunctorPlus ⋙ UC.rightDerivedFunctorPlus ≅
      (complexSheafUnderlying X).rightDerivedFunctorPlus ⋙ (G X).rightDerivedFunctorPlus :=
  (rightDerivedCompositionIsoOfExact (F X) UC).symm ≪≫ rightDerivedNatIso (forgetSectionsIso X) ≪≫
    rightDerivedCompositionIsoOfPreservesInjectives (complexSheafUnderlying X) (G X)

def complexUnderlyingHypercohomologyIso (K : CochainComplex.Plus (S X)) (n : ℤ) :
    UC.obj ((DerivedCategory.Plus.homologyFunctor C n).obj ((F X).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj K))) ≅
    (DerivedCategory.Plus.homologyFunctor Ab n).obj ((G X).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj ((complexSheafUnderlying X).mapCochainComplexPlus.obj K))) := by
  let R := (F X).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K)
  let e := (derivedExactCohomologyNatIso UC n).app R
  let g := (forgetDerivedSectionsIso X).app (DerivedCategory.Plus.Q.obj K)
  let U := complexSheafUnderlying X
  let u := @asIso _ _ _ _ (U.rightDerivedFunctorPlusUnit.app K) (isIso_rightDerivedUnit_of_exact U K)
  exact e.symm ≪≫ (DerivedCategory.Plus.homologyFunctor Ab n).mapIso
    (g ≪≫ (G X).rightDerivedFunctorPlus.mapIso u.symm)

/-- The comparison with the underlying additive hypercohomology is
natural for the original morphism of cochain complexes. -/
theorem complexUnderlyingHypercohomologyIso_natural {K L : CochainComplex.Plus (S X)}
    (f : K ⟶ L) (n : ℤ) :
    UC.map ((DerivedCategory.Plus.homologyFunctor C n).map ((F X).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map f))) ≫ (complexUnderlyingHypercohomologyIso X L n).hom =
    (complexUnderlyingHypercohomologyIso X K n).hom ≫
      (DerivedCategory.Plus.homologyFunctor Ab n).map ((G X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((complexSheafUnderlying X).mapCochainComplexPlus.map f))) := by
  let U := complexSheafUnderlying X
  let UF := U.rightDerivedFunctorPlus
  let A := (F X).rightDerivedFunctorPlus
  let B := (G X).rightDerivedFunctorPlus
  let DUC := UC.rightDerivedFunctorPlus
  let HC := DerivedCategory.Plus.homologyFunctor C n
  let HA := DerivedCategory.Plus.homologyFunctor Ab n
  let Z := DerivedCategory.Plus.Q (C := S X)
  let Q := DerivedCategory.Plus.Q (C := T X)
  let P := U.mapCochainComplexPlus
  let e := (derivedExactCohomologyNatIso UC n).inv
  let g := (forgetDerivedSectionsIso X).hom
  let t (J : CochainComplex.Plus (S X)) :=
    @asIso _ _ _ _ (U.rightDerivedFunctorPlusUnit.app J) (isIso_rightDerivedUnit_of_exact U J)
  have hU : UF.map (Z.map f) ≫ (t L).inv = (t K).inv ≫ Q.map (P.map f) := by
    apply (cancel_epi (t K).hom).mp
    rw [← Category.assoc,show (t K).hom ≫ UF.map (Z.map f) =
      Q.map (P.map f) ≫ (t L).hom from (U.rightDerivedFunctorPlusUnit.naturality f).symm]
    rw [Category.assoc,(t L).hom_inv_id,(t K).hom_inv_id_assoc]
    exact Category.comp_id (Q.map (P.map f))
  have hg : DUC.map (A.map (Z.map f)) ≫ g.app (Z.obj L) =
      g.app (Z.obj K) ≫ B.map (UF.map (Z.map f)) := g.naturality (Z.map f)
  have he : UC.map (HC.map (A.map (Z.map f))) ≫ e.app (A.obj (Z.obj L)) =
      e.app (A.obj (Z.obj K)) ≫ HA.map (DUC.map (A.map (Z.map f))) := e.naturality (A.map (Z.map f))
  change UC.map (HC.map (A.map (Z.map f))) ≫
      (e.app (A.obj (Z.obj L)) ≫ HA.map (g.app (Z.obj L) ≫ B.map (t L).inv)) =
    (e.app (A.obj (Z.obj K)) ≫ HA.map (g.app (Z.obj K) ≫ B.map (t K).inv)) ≫ HA.map (B.map (Q.map (P.map f)))
  rw [← Category.assoc,he]
  simp only [Category.assoc,← HA.map_comp]
  apply congrArg (fun a => e.app (A.obj (Z.obj K)) ≫ HA.map a)
  rw [← Category.assoc,hg,Category.assoc,← B.map_comp, hU,B.map_comp]

/-- The coefficient comparison on underived global cochains. -/
def complexUnderlyingGlobalCochainsIso (K : CochainComplex.Plus (S X)) :
    UC.mapCochainComplexPlus.obj ((F X).mapCochainComplexPlus.obj K) ≅
      (G X).mapCochainComplexPlus.obj ((complexSheafUnderlying X).mapCochainComplexPlus.obj K) :=
  (mapCochainComplexPlusCompNatIso (F X) UC (forgetSectionsIso X)).app K

/-- On the original cochains the forgetful comparison is compatible
with both derived global sections units. -/
theorem complexUnderlyingHypercohomologyIso_unit (K : CochainComplex.Plus (S X)) (n : ℤ) :
    let P := DerivedCategory.Plus.Q (C := C)
    let Q := DerivedCategory.Plus.Q (C := Ab)
    let A := DerivedCategory.Plus.homologyFunctor Ab n
    let H := DerivedCategory.Plus.homologyFunctor C n
    let W := (F X).mapCochainComplexPlus.obj K
    let u := @asIso _ _ _ _ (UC.rightDerivedFunctorPlusUnit.app W) (isIso_rightDerivedUnit_of_exact UC W)
    UC.map (H.map ((F X).rightDerivedFunctorPlusUnit.app K)) ≫
        (complexUnderlyingHypercohomologyIso X K n).hom =
      (derivedExactCohomologyNatIso UC n).inv.app (P.obj W) ≫
        A.map (u.inv ≫ Q.map (complexUnderlyingGlobalCochainsIso X K).hom ≫
          (G X).rightDerivedFunctorPlusUnit.app ((complexSheafUnderlying X).mapCochainComplexPlus.obj K)) := by
  let P := DerivedCategory.Plus.Q (C := C)
  let Q := DerivedCategory.Plus.Q (C := Ab)
  let A := DerivedCategory.Plus.homologyFunctor Ab n
  let H := DerivedCategory.Plus.homologyFunctor C n
  let U := complexSheafUnderlying X
  let W := (F X).mapCochainComplexPlus.obj K
  let W' := U.mapCochainComplexPlus.obj K
  let Z := (DerivedCategory.Plus.Q (C := S X)).obj K
  let T := (F X).rightDerivedFunctorPlus.obj Z
  let ξ := (derivedExactCohomologyNatIso UC n).inv
  let γ := (forgetDerivedSectionsIso X).hom.app Z
  let g := (G X).rightDerivedFunctorPlus
  let v := @asIso _ _ _ _ (U.rightDerivedFunctorPlusUnit.app K) (isIso_rightDerivedUnit_of_exact U K)
  let u := @asIso _ _ _ _ (UC.rightDerivedFunctorPlusUnit.app W) (isIso_rightDerivedUnit_of_exact UC W)
  let τ := (F X).rightDerivedFunctorPlusUnit.app K
  let a := Q.map (complexUnderlyingGlobalCochainsIso X K).hom
  let b := (G X).rightDerivedFunctorPlusUnit.app W'
  have hγ : u.hom ≫ UC.rightDerivedFunctorPlus.map τ ≫ γ = a ≫ b ≫ g.map v.hom := by
    let e := (rightDerivedCompositionIsoOfPreservesInjectives U (G X)).hom.app Z
    let d := ((rightDerivedCompositionIsoOfExact (F X) UC).symm ≪≫
      rightDerivedNatIso (forgetSectionsIso X)).hom.app Z
    have h₁ : u.hom ≫ UC.rightDerivedFunctorPlus.map τ ≫ d =
        a ≫ (U ⋙ G X).rightDerivedFunctorPlusUnit.app K :=
      rightDerivedCompNatIso_normalized (F X) UC (forgetSectionsIso X)
        (fun _ => isIso_rightDerivedUnit_of_exact UC _) K
    have h₂ : (U ⋙ G X).rightDerivedFunctorPlusUnit.app K ≫ e = b ≫ g.map v.hom :=
      rightDerivedCompositionOfPreservesInjectives_unit_app U (G X) K
    have hDef : γ = d ≫ e := by
      simp only [γ,d,e,forgetDerivedSectionsIso,Iso.trans_hom,NatTrans.comp_app,Category.assoc]
      rfl
    calc
      _ = (u.hom ≫ UC.rightDerivedFunctorPlus.map τ ≫ d) ≫ e := by
        rw [hDef]
        simp only [Category.assoc]
      _ = (a ≫ (U ⋙ G X).rightDerivedFunctorPlusUnit.app K) ≫ e := congrArg (· ≫ e) h₁
      _ = _ := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) h₂)
  have hγ' : UC.rightDerivedFunctorPlus.map τ ≫ γ ≫ g.map v.inv = u.inv ≫ a ≫ b := by
    apply (cancel_epi u.hom).mp
    calc
      _ = (u.hom ≫ UC.rightDerivedFunctorPlus.map τ ≫ γ) ≫ g.map v.inv := by simp only [Category.assoc]
      _ = (a ≫ b ≫ g.map v.hom) ≫ g.map v.inv := congrArg (· ≫ g.map v.inv) hγ
      _ = u.hom ≫ u.inv ≫ a ≫ b := by
        simp only [Category.assoc,Iso.hom_inv_id_assoc,← g.map_comp,v.hom_inv_id]
        exact (congrArg (fun m => a ≫ b ≫ m) (g.map_id _)).trans
          (congrArg (a ≫ ·) (Category.comp_id b))
  change UC.map (H.map τ) ≫ ξ.app T ≫ A.map (γ ≫ g.map v.inv) =
    ξ.app (P.obj W) ≫ A.map (u.inv ≫ a ≫ b)
  rw [reassoc_of% (ξ.naturality τ),← A.map_comp,hγ']

#print axioms complexUnderlyingHypercohomologyIso
#print axioms complexUnderlyingHypercohomologyIso_natural
#print axioms complexUnderlyingHypercohomologyIso_unit

end
end MumfordUpstream
