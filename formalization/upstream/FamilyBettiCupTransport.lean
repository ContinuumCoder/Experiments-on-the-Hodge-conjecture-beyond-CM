import MumfordUpstream.LocalSystemBilinearTransport
import MumfordUpstream.CurveFibreClassContinuation
import MumfordUpstream.FiberLocalSystem
import OAI.AlgebraicTopology.Kunneth.CupPullbackSingular

/-! The actual Betti fibre cup product commutes with parallel transport
in all three degrees. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory TopologicalSpace TopCat.Presheaf Opposite Set
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk Mumford.FiberLocalSystem
open Mumford.SimplyConnectedLocalSheaf
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.LocalSystemTransportNaturality
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Kunneth.CupPullbackSingular.Construction.CupPullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev M := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Op {S : TopCat.{0}} (W : Opens S) := (Opens.toTopCat S).obj W
local instance familyBettiCupTransportDerived (S : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

private theorem germ_injective_on_preconnected {S : TopCat.{0}} (A : RationalSheaves S)
    (hA : HasLocalGermBasis A) (W : Opens S) [PreconnectedSpace W] (x : W) :
    Function.Injective (germ A.obj W x.val x.property).hom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let Z : Set W := {y | germ A.obj W y.val y.property z = 0}
  have hLocal (y : W) : ∃ U : Opens S, y.val ∈ U ∧ ∀ t : W, t.val ∈ U → (t ∈ Z ↔ y ∈ Z) := by
    obtain ⟨U,hy,hUW,hU⟩ := hA y.val W y.property
    let v := A.obj.map (homOfLE hUW).op z
    have h (t : W) (ht : t.val ∈ U) : t ∈ Z ↔ v = 0 := by
      change germ A.obj W t.val t.property z = 0 ↔ _
      rw [← germ_res_apply A.obj (homOfLE hUW) t.val ht z]
      exact map_eq_zero_iff _ (hU t.val ht).injective
    exact ⟨U,hy,fun t ht => (h t ht).trans (h y hy).symm⟩
  have ho : IsOpen Z := isOpen_iff_forall_mem_open.mpr fun y hy => by
    obtain ⟨U,hyU,hU⟩ := hLocal y
    exact ⟨Subtype.val ⁻¹' U,fun t ht => (hU t ht).mpr hy,U.isOpen.preimage continuous_subtype_val,hyU⟩
  have hc : IsClosed Z := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun y hy => by
    obtain ⟨U,hyU,hU⟩ := hLocal y
    exact ⟨Subtype.val ⁻¹' U,fun t ht htZ => hy ((hU t ht).mp htZ),
      U.isOpen.preimage continuous_subtype_val,hyU⟩)
  have hTop : Z = Set.univ := (show IsClopen Z from ⟨hc,ho⟩).eq_univ ⟨x,hz⟩
  apply TopCat.Presheaf.section_ext A W z 0
  intro y hy
  have h : (⟨y,hy⟩ : W) ∈ Z := hTop ▸ Set.mem_univ _
  exact h.trans (map_zero _).symm

variable {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
  [StronglyLocallyContractibleSpace X] [MetrizableSpace X] [LocallyPathConnectedSpace S]
  (J : InjectiveResolution (constantRationalSheaf X))

private abbrev R (n : ℕ) :=
  (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f)
private abbrev P (n : ℕ) := fiberBettiPresheaf f n
private abbrev read (n : ℕ) (x : S) := derivedStalkToFiberBetti f J n x
private abbrev φ (n : ℕ) := bettiPresheafToDirectImage (f := f) J n

private theorem derivedStalk_BettiSection (n : ℕ) (W : Opens S) (x : W)
    (z : (P f n).obj (op W)) :
    read f J n x.val (germ (R f n).obj W x.val x.property ((φ f J n).app (op W) z)) =
      Functor.singularCohomologyPullback Q (fiberToOpen f x.val W x.property) n z := by
  rw [← stalkFunctor_map_germ_apply W x.val x.property (φ f J n) z,
    bettiPresheafToDirectImage_stalk]
  change stalkToFiberBetti f x.val n ((directImageBettiStalkIso f J n x.val).hom
    ((directImageBettiStalkIso f J n x.val).inv (germ (P f n) W x.val x.property z))) = _
  rw [Iso.inv_hom_id_apply]
  exact ConcreteCategory.congr_hom (germ_stalkToFiberBetti f x.val n W x.property) z

/-- Cup products of two arbitrary classes on a fibre commute with
transport along the native higher direct images. -/
theorem transport_preserves_fibreCup
    (hchart : ∀ (x : S) (V : Opens S), x ∈ V → ∃ (W : Opens S), x ∈ W ∧ W ≤ V ∧
      IsPreconnected (W : Set S) ∧ ∀ y (hy : y ∈ W), Nonempty (ProductChart f y W hy))
    (p q : ℕ) (T : LocalSystemPathTransport (R f p)) (U : LocalSystemPathTransport (R f q))
    (V : LocalSystemPathTransport (R f (p + q)))
    (hT : IsLocalSectionTransport T) (hU : IsLocalSectionTransport U) (hV : IsLocalSectionTransport V)
    {s t : S} (η : Path.Homotopic.Quotient s t) (a : directImageStalk f p s) (b : directImageStalk f q s) :
    let readIso (n : ℕ) (x : S) : IsIso (read f J n x) := by
      let _ : IsIso (stalkToFiberBetti f x n) :=
        stalkToFiberBetti_isIso f x n (fun W hx => by
          obtain ⟨A,hA,hLe,_,hProd⟩ := hchart x W hx
          exact ⟨A,hA,hLe,hProd x hA⟩)
      unfold read derivedStalkToFiberBetti
      infer_instance
    let cup (x : S) (u : directImageStalk f p x) (v : directImageStalk f q x) :=
      letI := readIso (p + q) x
      (asIso (read f J (p + q) x)).inv
        (singularCohomologyCup (fiberSpace f x) p q (read f J p x u) (read f J q x v))
    cup t (T.along η a) (U.along η b) = V.along η (cup s a b) := by
  intro readIso cup
  apply binary_transport_natural_of_local T U V cup _ η a b
  intro x
  obtain ⟨W,hW,_,hConn,hProd⟩ := hchart x ⊤ trivial
  let _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hConn
  have represented (n : ℕ) (y : W) (a : directImageStalk f n y.val) :
      ∃ c : (P f n).obj (op W), germ (R f n).obj W y.val y.property ((φ f J n).app (op W) c) = a := by
    let _ : IsIso (read f J n y.val) := readIso n y.val
    let _ := fiberToOpen_isIso (hProd y.val y.property).some n
    obtain ⟨c,hc⟩ := (ConcreteCategory.bijective_of_isIso
      (Functor.singularCohomologyPullback Q (fiberToOpen f y.val W y.property) n)).surjective (read f J n y.val a)
    exact ⟨c,(ConcreteCategory.bijective_of_isIso (read f J n y.val)).injective
      ((derivedStalk_BettiSection f J n W y c).trans hc)⟩
  have hG (n : ℕ) (y : S) (hy : y ∈ W) : IsIso (germ (R f n).obj W y hy) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨germ_injective_on_preconnected (R f n)
      (directImage_hasLocalGermBasis f J n hchart) W ⟨y,hy⟩,fun a => ?_⟩
    obtain ⟨c,hc⟩ := represented n ⟨y,hy⟩ a
    exact ⟨(φ f J n).app (op W) c,hc⟩
  refine ⟨W,hW,fun u v r a b => ?_⟩
  obtain ⟨c,rfl⟩ := represented p u a
  obtain ⟨d,rfl⟩ := represented q u b
  let Z := Op ((Opens.map f).obj W)
  let z := singularCohomologyCup Z p q c d
  have compat (y : W) :
      cup y.val (germ (R f p).obj W y.val y.property ((φ f J p).app (op W) c))
        (germ (R f q).obj W y.val y.property ((φ f J q).app (op W) d)) =
      germ (R f (p + q)).obj W y.val y.property ((φ f J (p + q)).app (op W) z) := by
    let _ : IsIso (read f J (p + q) y.val) := readIso (p + q) y.val
    apply (ConcreteCategory.bijective_of_isIso (read f J (p + q) y.val)).injective
    change (asIso (read f J (p + q) y.val)).hom ((asIso (read f J (p + q) y.val)).inv _) = _
    rw [Iso.inv_hom_id_apply, derivedStalk_BettiSection, derivedStalk_BettiSection, derivedStalk_BettiSection]
    exact (singularCohomologyCup_pullback (fiberToOpen f y.val W y.property) p q c d).symm
  rw [hT W (hG p) u v r, hU W (hG q) u v r, compat u, compat v, hV W (hG (p + q)) u v r]

#print axioms transport_preserves_fibreCup

/-- The zero relation for the cup product can be transported without
choosing volume forms or orientations of individual fibres. -/
theorem transport_preserves_fibreCup_zero
    (hchart : ∀ (x : S) (V : Opens S), x ∈ V → ∃ (W : Opens S), x ∈ W ∧ W ≤ V ∧
      IsPreconnected (W : Set S) ∧ ∀ y (hy : y ∈ W), Nonempty (ProductChart f y W hy))
    (p q : ℕ) (T : LocalSystemPathTransport (R f p)) (U : LocalSystemPathTransport (R f q))
    (V : LocalSystemPathTransport (R f (p + q)))
    (hT : IsLocalSectionTransport T) (hU : IsLocalSectionTransport U) (hV : IsLocalSectionTransport V)
    {s t : S} (η : Path.Homotopic.Quotient s t) (a : directImageStalk f p s) (b : directImageStalk f q s) :
    singularCohomologyCup (fiberSpace f t) p q (read f J p t (T.along η a))
      (read f J q t (U.along η b)) = 0 ↔
    singularCohomologyCup (fiberSpace f s) p q (read f J p s a) (read f J q s b) = 0 := by
  have hIso (n : ℕ) (x : S) : IsIso (read f J n x) := by
    let _ : IsIso (stalkToFiberBetti f x n) :=
      stalkToFiberBetti_isIso f x n (fun W hx => by
        obtain ⟨A,hA,hLe,_,hProd⟩ := hchart x W hx
        exact ⟨A,hA,hLe,hProd x hA⟩)
    unfold read derivedStalkToFiberBetti
    infer_instance
  letI := hIso (p + q) s
  letI := hIso (p + q) t
  let A := (asIso (read f J (p + q) s)).inv
  let B := (asIso (read f J (p + q) t)).inv
  let x := singularCohomologyCup (fiberSpace f s) p q (read f J p s a) (read f J q s b)
  let y := singularCohomologyCup (fiberSpace f t) p q (read f J p t (T.along η a))
    (read f J q t (U.along η b))
  have h : B y = V.along η (A x) := transport_preserves_fibreCup f J hchart p q T U V hT hU hV η a b
  calc
    y = 0 ↔ B y = 0 := (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso B).injective).symm
    _ ↔ V.along η (A x) = 0 := by rw [h]
    _ ↔ A x = 0 := (V.along η).map_eq_zero_iff
    _ ↔ x = 0 := map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso A).injective

#print axioms transport_preserves_fibreCup_zero

end
end MumfordUpstream.FamilyBettiPullback
