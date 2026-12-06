import Mumford.EtaleGermTransport
import Mumford.DeligneIntersectionBoundary
import Mumford.LocalSystemKernel
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Tactic.FinCases

/-! Rational linear continuation of germs in local systems. -/

namespace Mumford.RationalLocalSystemTransport

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Presheaf
open Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf Mumford.LocalSystemKernel
open Mumford.EtaleGermTransport
open Mumford.CoveringPathTransport

noncomputable section

private abbrev Q := ModuleCat.{0} ℚ
private abbrev ST {X : TopCat.{0}} (x : X) := rationalStalkFunctor x

private theorem cover {X : TopCat.{0}} (F : RationalSheaves X) (hF : HasLocalGermBasis F) :
    IsCoveringMap (EtaleSpace.base (F := F.obj)) :=
  EtaleSpace.isCoveringMap_base (F := F.obj) (hF.hasLocalGermCharts)

private abbrev along {X : TopCat.{0}} (F : RationalSheaves X) (hF : HasLocalGermBasis F)
    {s t : X} (p : Path.Homotopic.Quotient s t) :=
  germAlong F.obj (cover F hF) p

private theorem along_natural {X : TopCat.{0}} {F G : RationalSheaves X}
    (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G) (f : F ⟶ G)
    {s t : X} (p : Path.Homotopic.Quotient s t) (x : (ST s).obj F) :
    ((ST t).map f) (along F hF p x) = along G hG p (((ST s).map f) x) :=
  germAlong_natural ((sheafToPresheaf (Opens.grothendieckTopology X) Q).map f)
    (cover F hF) (cover G hG) p x

local instance stalkAdditive {X : TopCat.{0}} (x : X) : (ST x).Additive := by
  unfold ST rationalStalkFunctor
  infer_instance

local instance finiteSheafBiproducts (X : TopCat.{0}) :
    HasFiniteBiproducts (RationalSheaves X) := HasFiniteBiproducts.of_hasFiniteProducts

private theorem along_add {X : TopCat.{0}} [LocallyConnectedSpace X] (F : RationalSheaves X)
    (hF : HasLocalGermBasis F) {s t : X} (p : Path.Homotopic.Quotient s t)
    (a b : (ST s).obj F) : along F hF p (a+b) = along F hF p a + along F hF p b := by
  let C : Fin 2 → RationalSheaves X := fun _ => F
  let D := ⨁ C
  let hD : HasLocalGermBasis D := biproduct_hasLocalGermBasis C (fun _ => hF)
  let ι₀ : F ⟶ D := biproduct.ι C 0
  let ι₁ : F ⟶ D := biproduct.ι C 1
  let π₀ : D ⟶ F := biproduct.π C 0
  let π₁ : D ⟶ F := biproduct.π C 1
  let w := ((ST s).map ι₀) a + ((ST s).map ι₁) b
  have hi00 : ι₀ ≫ π₀ = 𝟙 F := biproduct.ι_π_self C 0
  have hi11 : ι₁ ≫ π₁ = 𝟙 F := biproduct.ι_π_self C 1
  have hi01 : ι₀ ≫ π₁ = 0 := biproduct.ι_π_ne C (by decide)
  have hi10 : ι₁ ≫ π₀ = 0 := biproduct.ι_π_ne C (by decide)
  have hs00 : (ST s).map ι₀ ≫ (ST s).map π₀ = 𝟙 _ := by
    rw [← Functor.map_comp,hi00,(ST s).map_id]
  have hs11 : (ST s).map ι₁ ≫ (ST s).map π₁ = 𝟙 _ := by
    rw [← Functor.map_comp,hi11,(ST s).map_id]
  have hs01 : (ST s).map ι₀ ≫ (ST s).map π₁ = 0 := by
    rw [← Functor.map_comp,hi01,Functor.map_zero]
  have hs10 : (ST s).map ι₁ ≫ (ST s).map π₀ = 0 := by
    rw [← Functor.map_comp,hi10,Functor.map_zero]
  have hw₀ : ((ST s).map π₀) w = a := by
    simp only [w,map_add,← ConcreteCategory.comp_apply,hs00,hs10,
      ConcreteCategory.id_apply]
    change a + 0 = a
    exact add_zero a
  have hw₁ : ((ST s).map π₁) w = b := by
    simp only [w,map_add,← ConcreteCategory.comp_apply,hs11,hs01,
      ConcreteCategory.id_apply]
    change 0 + b = b
    exact zero_add b
  have hSum (x : X) (v : (ST x).obj D) :
      ((ST x).map (π₀+π₁)) v = ((ST x).map π₀) v + ((ST x).map π₁) v := by
    rw [Functor.map_add]
    rfl
  have hwSum : ((ST s).map (π₀+π₁)) w = a+b := by rw [hSum,hw₀,hw₁]
  let v : (ST t).obj D := along D hD p w
  have hNat : ((ST t).map (π₀+π₁)) v = along F hF p (((ST s).map (π₀+π₁)) w) :=
    along_natural (F := D) (G := F) hD hF (π₀+π₁) p w
  have hNat₀ : ((ST t).map π₀) v = along F hF p (((ST s).map π₀) w) :=
    along_natural (F := D) (G := F) hD hF π₀ p w
  have hNat₁ : ((ST t).map π₁) v = along F hF p (((ST s).map π₁) w) :=
    along_natural (F := D) (G := F) hD hF π₁ p w
  rw [hwSum, hSum t v, hNat₀, hNat₁, hw₀, hw₁] at hNat
  exact hNat.symm

def linearTransport {X : TopCat.{0}} [LocallyConnectedSpace X] (F : RationalSheaves X)
    (hF : HasLocalGermBasis F) {s t : X} (p : Path.Homotopic.Quotient s t) :
    (ST s).obj F ≃ₗ[ℚ] (ST t).obj F :=
  LinearEquiv.ofBijective
    (AddMonoidHom.mk' (along F hF p) (along_add F hF p)).toRatLinearMap
    ((stalkEquivFibre F.obj t).symm.bijective.comp
      ((transport_bijective (cover F hF) p).comp (stalkEquivFibre F.obj s).bijective))

theorem linearTransport_refl {X : TopCat.{0}} [LocallyConnectedSpace X] (F : RationalSheaves X)
    (hF : HasLocalGermBasis F) (s : X) (a : (ST s).obj F) :
    linearTransport F hF (Path.Homotopic.Quotient.refl s) a = a :=
  germAlong_refl F.obj (cover F hF) s a

theorem linearTransport_trans {X : TopCat.{0}} [LocallyConnectedSpace X] (F : RationalSheaves X)
    (hF : HasLocalGermBasis F) {s t u : X} (p : Path.Homotopic.Quotient s t)
    (q : Path.Homotopic.Quotient t u) (a : (ST s).obj F) :
    linearTransport F hF (p.trans q) a = linearTransport F hF q (linearTransport F hF p a) :=
  germAlong_trans F.obj (cover F hF) p q a

theorem linearTransport_natural {X : TopCat.{0}} [LocallyConnectedSpace X] {F G : RationalSheaves X}
    (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G) (f : F ⟶ G)
    {s t : X} (p : Path.Homotopic.Quotient s t) (a : (ST s).obj F) :
    ((ST t).map f) (linearTransport F hF p a) = linearTransport G hG p (((ST s).map f) a) :=
  along_natural hF hG f p a

theorem linearTransport_local_section {X : TopCat.{0}} [LocallyConnectedSpace X] {F : RationalSheaves X}
    (hF : HasLocalGermBasis F) (U : Opens X) (hU : ∀ x (hx : x ∈ U), IsIso (TopCat.Presheaf.germ F.obj U x hx))
    (s t : U) (p : Path.Homotopic.Quotient s t) (a : F.obj.obj (op U)) :
    linearTransport F hF (p.map U.inclusion'.hom) (TopCat.Presheaf.germ F.obj U s.val s.property a) =
      TopCat.Presheaf.germ F.obj U t.val t.property a := by
  have hU' (x : X) (hx : x ∈ U) : Function.Bijective (TopCat.Presheaf.germ F.obj U x hx) := by
    let := hU x hx
    exact ConcreteCategory.bijective_of_isIso _
  exact germAlong_local_section F.obj (cover F hF) U hU' p a

/-- A morphism of rational local systems on a path-connected space is determined by one stalk. -/
theorem hom_ext_of_one_stalk {X : TopCat.{0}} [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {F G : RationalSheaves X} (hF : HasLocalGermBasis F) (hG : HasLocalGermBasis G)
    (s : X) {f g : F ⟶ G} (h : (ST s).map f = (ST s).map g) : f = g := by
  have hAll (x : X) : (ST x).map f = (ST x).map g := by
    let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s x)
    apply ConcreteCategory.hom_ext
    intro v
    obtain ⟨a, rfl⟩ := (linearTransport F hF p).surjective v
    rw [linearTransport_natural hF hG f, linearTransport_natural hF hG g, h]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro a
  refine TopCat.Presheaf.section_ext G V.unop _ _ (fun x hx => ?_)
  have hf := TopCat.Presheaf.stalkFunctor_map_germ_apply V.unop x hx f.hom a
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply V.unop x hx g.hom a
  exact hf.symm.trans ((ConcreteCategory.congr_hom (hAll x) _).trans hg)

#print axioms linearTransport_local_section
#print axioms hom_ext_of_one_stalk

#print axioms linearTransport

end

end Mumford.RationalLocalSystemTransport
