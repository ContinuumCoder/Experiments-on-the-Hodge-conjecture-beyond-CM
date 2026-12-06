import MumfordUpstream.FibreGermBaseChange
import MumfordUpstream.StratifiedProductFiber

/-! Base-preserving product charts and fibre homeomorphisms after
topological base change. -/

namespace Mumford.FiberBettiStalk

open CategoryTheory TopologicalSpace
open MumfordUpstream.StratifiedProductFiber

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

variable {X Y S T : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ T}
  {a : Y ⟶ X} {b : T ⟶ S}

private abbrev MatchingPoints (f : X ⟶ S) (b : T ⟶ S) :=
  { z : X × T // f z.1 = b z.2 }

private theorem pointCondition (w : a ≫ f = g ≫ b) (y : Y) : f (a y) = b (g y) :=
  ConcreteCategory.congr_hom w y

/-- The product topology on the actual Cartesian square of point spaces. -/
structure CartesianFibreSquare (f : X ⟶ S) (g : Y ⟶ T) (a : Y ⟶ X) (b : T ⟶ S) where
  points : Y ≃ₜ MatchingPoints f b
  first (y : Y) : (points y).val.1 = a y
  second (y : Y) : (points y).val.2 = g y

theorem CartesianFibreSquare.of_compact [CompactSpace Y] [T2Space X] [T2Space T]
    (w : a ≫ f = g ≫ b)
    (h : Function.Bijective (fun y : Y => (⟨(a y,g y),pointCondition w y⟩ : MatchingPoints f b))) :
    Nonempty (CartesianFibreSquare f g a b) := by
  let e := Equiv.ofBijective _ h
  have he : Continuous e := (a.hom.continuous.prodMk g.hom.continuous).subtype_mk _
  exact ⟨⟨he.homeoOfEquivCompactToT2, fun _ => rfl, fun _ => rfl⟩⟩

variable (D : CartesianFibreSquare f g a b)

private theorem first_inverse (z : MatchingPoints f b) : a (D.points.symm z) = z.val.1 :=
  (D.first _).symm.trans (congrArg (fun v : MatchingPoints f b => v.val.1) (D.points.apply_symm_apply z))

private theorem second_inverse (z : MatchingPoints f b) : g (D.points.symm z) = z.val.2 :=
  (D.second _).symm.trans (congrArg (fun v : MatchingPoints f b => v.val.2) (D.points.apply_symm_apply z))

/-- The homeomorphism on a literal fibre has the prescribed map to the
original total space. -/
def CartesianFibreSquare.fibre (t : T) : fiberSpace g t ≃ₜ fiberSpace f (b t) := by
  let up (x : fiberSpace f (b t)) : MatchingPoints f b := ⟨(x.val,t),x.property⟩
  let c (y : fiberSpace g t) : f (a y.val) = b t :=
    (congrArg f (D.first y.val)).symm.trans <|
      (D.points y.val).property.trans (congrArg b ((D.second y.val).trans y.property))
  refine ⟨⟨fun y => ⟨a y.val,c y⟩, fun x => ⟨D.points.symm (up x),second_inverse D (up x)⟩,?_,?_⟩,?_,?_⟩
  · intro y
    apply Subtype.ext
    change D.points.symm (up ⟨a y.val,c y⟩) = y.val
    apply D.points.injective
    rw [D.points.apply_symm_apply]
    exact Subtype.ext (Prod.ext (D.first y.val).symm ((D.second y.val).trans y.property).symm)
  · intro x
    exact Subtype.ext (first_inverse D (up x))
  · exact (a.hom.continuous.comp continuous_subtype_val).subtype_mk c
  · have hUp : Continuous up := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    exact (D.points.symm.continuous.comp hUp).subtype_mk _

theorem CartesianFibreSquare.fibre_hom (w : a ≫ f = g ≫ b) (t : T) :
    (TopCat.isoOfHomeo (D.fibre t)).hom = fibreBaseChangeMap w t := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro y
  rfl

variable {R : Set X} {s : S} {U : Opens S} (C : StratifiedProductChart f R s U)

private abbrev fTop (f : X ⟶ S) (U : Opens S) := (Opens.map f).obj U

private def pointInChart (V : Opens T) (hVU : V ≤ (Opens.map b).obj U) (y : fTop g V) : fTop f U :=
  ⟨a y.val, by
    change f (a y.val) ∈ U
    have h : (D.points y.val).val.2 ∈ V := (D.second y.val).symm ▸ y.property
    have hGoal : f (a y.val) = b (D.points y.val).val.2 :=
      (congrArg f (D.first y.val)).symm.trans (D.points y.val).property
    exact hGoal.symm ▸ hVU h⟩

private theorem continuous_pointInChart (V : Opens T) (hVU : V ≤ (Opens.map b).obj U) :
    Continuous (pointInChart D V hVU) :=
  (a.hom.continuous.comp continuous_subtype_val).subtype_mk _

private def pointOverChart (V : Opens T) (hVU : V ≤ (Opens.map b).obj U)
    (p : V × fiberSpace f s) : MatchingPoints f b :=
  ⟨((C.homeomorph (⟨b p.1.val,hVU p.1.property⟩,p.2)).val,p.1.val),C.projection _⟩

private theorem continuous_pointOverChart (V : Opens T) (hVU : V ≤ (Opens.map b).obj U) :
    Continuous (pointOverChart C V hVU) := by
  let j : V → U := fun v => ⟨b v.val,hVU v.property⟩
  have hj : Continuous j := (b.hom.continuous.comp continuous_subtype_val).subtype_mk _
  exact ((continuous_subtype_val.comp (C.homeomorph.continuous.comp
    ((hj.comp continuous_fst).prodMk continuous_snd))).prodMk
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _

private def chartPointToProduct (V : Opens T) (hVU : V ≤ (Opens.map b).obj U) (y : fTop g V) :
    V × fiberSpace f s :=
  (⟨g y.val,y.property⟩,(C.homeomorph.symm (pointInChart D V hVU y)).2)

private theorem continuous_chartPointToProduct (V : Opens T) (hVU : V ≤ (Opens.map b).obj U) :
    Continuous (chartPointToProduct D C V hVU) :=
  ((g.hom.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp (C.homeomorph.symm.continuous.comp (continuous_pointInChart D V hVU)))

private def productToChartPoint (V : Opens T) (hVU : V ≤ (Opens.map b).obj U)
    (p : V × fiberSpace f s) : fTop g V :=
  ⟨D.points.symm (pointOverChart C V hVU p), by
    change g (D.points.symm (pointOverChart C V hVU p)) ∈ V
    rw [second_inverse]
    exact p.1.property⟩

private theorem continuous_productToChartPoint (V : Opens T) (hVU : V ≤ (Opens.map b).obj U) :
    Continuous (productToChartPoint D C V hVU) :=
  (D.points.symm.continuous.comp (continuous_pointOverChart C V hVU)).subtype_mk _

private theorem productToChartPoint_left (V : Opens T) (hVU : V ≤ (Opens.map b).obj U)
    (y : fTop g V) : productToChartPoint D C V hVU (chartPointToProduct D C V hVU y) = y := by
  let k := C.homeomorph.symm (pointInChart D V hVU y)
  have hk : k.1.val = b (g y.val) := by
    have h := C.projection k
    rw [show C.homeomorph k = pointInChart D V hVU y from C.homeomorph.apply_symm_apply _] at h
    exact h.symm.trans ((congrArg f (D.first y.val)).symm.trans
      ((D.points y.val).property.trans (congrArg b (D.second y.val))))
  have hProd : (⟨b (g y.val),hVU y.property⟩,k.2) = k := Prod.ext (Subtype.ext hk.symm) rfl
  apply Subtype.ext
  apply D.points.injective
  change D.points (D.points.symm (pointOverChart C V hVU _)) = _
  rw [D.points.apply_symm_apply]
  apply Subtype.ext
  refine Prod.ext ?_ (D.second y.val).symm
  change (C.homeomorph (⟨b (g y.val),hVU y.property⟩,k.2)).val = _
  rw [hProd]
  exact (congrArg Subtype.val (C.homeomorph.apply_symm_apply (pointInChart D V hVU y))).trans
    (D.first y.val).symm

private theorem productToChartPoint_right (V : Opens T) (hVU : V ≤ (Opens.map b).obj U)
    (p : V × fiberSpace f s) : chartPointToProduct D C V hVU (productToChartPoint D C V hVU p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    exact second_inverse D (pointOverChart C V hVU p)
  · have hp : pointInChart D V hVU (productToChartPoint D C V hVU p) =
        C.homeomorph (⟨b p.1.val,hVU p.1.property⟩,p.2) :=
      Subtype.ext (first_inverse D (pointOverChart C V hVU p))
    change (C.homeomorph.symm (pointInChart D V hVU (productToChartPoint D C V hVU p))).2 = _
    rw [hp, C.homeomorph.symm_apply_apply]

/-- Restrict the pullback chart to any open contained in the inverse image
of the original trivializing open. The product is over that smaller open. -/
def CartesianFibreSquare.productOnOpen (V : Opens T) (hVU : V ≤ (Opens.map b).obj U) :
    (V × fiberSpace f s) ≃ₜ fTop g V where
  toFun := productToChartPoint D C V hVU
  invFun := chartPointToProduct D C V hVU
  left_inv := productToChartPoint_right D C V hVU
  right_inv := productToChartPoint_left D C V hVU
  continuous_toFun := continuous_productToChartPoint D C V hVU
  continuous_invFun := continuous_chartPointToProduct D C V hVU

theorem CartesianFibreSquare.productOnOpen_over (V : Opens T) (hVU : V ≤ (Opens.map b).obj U)
    (p : V × fiberSpace f s) : g ((D.productOnOpen C V hVU) p).val = p.1.val :=
  second_inverse D (pointOverChart C V hVU p)

/-- The pulled-back chart uses the inclusion of the actual fibre. -/
def CartesianFibreSquare.contractibleProductOnOpen {t : T} (V : Opens T) (ht : t ∈ V)
    (hVU : V ≤ (Opens.map b).obj U)
    (hContract : ContinuousMap.Homotopy (.const V ⟨t,ht⟩) (.id V)) :
    ProductChart g t V ht := by
  let k := C.fibreHomeomorph (hVU ht)
  let f₀ := (D.fibre t).trans k.symm
  let e := ((Homeomorph.refl V).prodCongr f₀).trans (D.productOnOpen C V hVU)
  refine ⟨TopCat.isoOfHomeo e,hContract,?_⟩
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  change D.points.symm (pointOverChart C V hVU (⟨t,ht⟩,f₀ y)) = y.val
  apply D.points.injective
  rw [D.points.apply_symm_apply]
  apply Subtype.ext
  refine Prod.ext ?_ ((D.second y.val).trans y.property).symm
  have hy : k (f₀ y) = D.fibre t y := k.apply_symm_apply (D.fibre t y)
  exact (congrArg Subtype.val hy).trans (D.first y.val).symm

include D C in
theorem CartesianFibreSquare.stalkToFibre_isIso {t : T} (ht : b t ∈ U) (n : ℕ)
    (hT : ∀ (W : Opens T), t ∈ W → ∃ (V : Opens T) (htV : t ∈ V), V ≤ W ∧
      Nonempty (ContinuousMap.Homotopy (.const V ⟨t,htV⟩) (.id V))) :
    IsIso (stalkToFiberBetti g t n) := by
  apply stalkToFiberBetti_isIso
  intro W htW
  obtain ⟨V,htV,hV,⟨hContract⟩⟩ := hT (W ⊓ (Opens.map b).obj U) ⟨htW,ht⟩
  exact ⟨V,htV,hV.trans inf_le_left,
    ⟨D.contractibleProductOnOpen C V htV (hV.trans inf_le_right) hContract⟩⟩

#print axioms CartesianFibreSquare.of_compact
#print axioms CartesianFibreSquare.fibre_hom
#print axioms CartesianFibreSquare.productOnOpen_over
#print axioms CartesianFibreSquare.stalkToFibre_isIso

end

end Mumford.FiberBettiStalk
