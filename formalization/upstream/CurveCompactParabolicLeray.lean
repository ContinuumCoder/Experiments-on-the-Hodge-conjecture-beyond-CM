import MumfordUpstream.CurveCoverCompactImage
import MumfordUpstream.DerivedRestrictionAdjunction
import Mumford.LeraySingleLayer

/-! # From compact cohomology to the parabolic Leray term

The rational consequence of a split projective direct image needed in
§2.4 can be expressed using the actual lower truncations at the compact
and open bases. A retraction of the compact lower truncation suffices.
-/

namespace MumfordUpstream.CurveCompactParabolicLeray

open CategoryTheory Limits TopologicalSpace Mumford.DeligneIntersectionComplex
open Mumford.CurveDerivedPushforward
open MumfordUpstream.DerivedRestrictionAdjunction MumfordUpstream.DerivedExactTruncation
open MumfordUpstream.DerivedExactTruncationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint

local instance (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance {S B : TopCat.{0}} (j : S ⟶ B) : (rationalSheafPushforward j).Additive where
  map_add := by intros; rfl

private abbrev D (X : TopCat.{0}) := DerivedCategory.Plus (RationalSheaves X)
private abbrev H (X : TopCat.{0}) (n : ℤ) := rationalHypercohomology X n
private abbrev t (X : TopCat.{0}) := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
private abbrev low {X : TopCat.{0}} (q : ℤ) (P : D X) := ((t X).truncLE q).obj P
private abbrev incl {X : TopCat.{0}} (q : ℤ) (P : D X) : low q P ⟶ P := ((t X).truncLEι q).app P

variable {S B : TopCat.{0}} (j : S ⟶ B)
  (G : RationalSheaves B ⥤ RationalSheaves S) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (adj : G ⊣ rationalSheafPushforward j)

private abbrev R := G.rightDerivedFunctorPlus
private abbrev J := derivedRationalPushforward j
private abbrev a := exactLeftDerivedAdjunction G (rationalSheafPushforward j) adj

/-- The induced restriction on hypercohomology, defined by the derived
adjunction and the native sections comparison. -/
def derivedRestriction (n : ℤ) {P : D B} {Q : D S} (e : (R G).obj P ⟶ Q) :
    (H B n).obj P ⟶ (H S n).obj Q :=
  (H B n).map ((a j G adj).homEquiv P Q e) ≫ (hypercohomology_pushforwardIso j n Q).hom

private theorem hypercohomology_pushforwardIso_naturality (n : ℤ) {A C : D S} (v : A ⟶ C) :
    (H B n).map ((J j).map v) ≫ (hypercohomology_pushforwardIso j n C).hom =
      (hypercohomology_pushforwardIso j n A).hom ≫ (H S n).map v := by
  let c := derivedSections_pushforwardIso j
  let h := DerivedCategory.Plus.homologyFunctor Coeff n
  have hn := congrArg h.map (c.hom.naturality v)
  change h.map ((derivedRationalGlobalSections B).map ((J j).map v) ≫ c.hom.app C) =
    h.map (c.hom.app A ≫ (derivedRationalGlobalSections S).map v) at hn
  rw [Functor.map_comp, Functor.map_comp] at hn
  exact hn

private theorem derivedRestriction_naturality (n : ℤ) {P P' : D B} {Q Q' : D S}
    (e : (R G).obj P ⟶ Q) (e' : (R G).obj P' ⟶ Q') (u : P ⟶ P') (v : Q ⟶ Q')
    (h : (R G).map u ≫ e' = e ≫ v) :
    (H B n).map u ≫ derivedRestriction j G adj n e' =
      derivedRestriction j G adj n e ≫ (H S n).map v := by
  let A := a j G adj
  have he : u ≫ A.homEquiv P' Q' e' = A.homEquiv P Q e ≫ (J j).map v := by
    rw [← A.homEquiv_naturality_left u e', h, A.homEquiv_naturality_right e v]
  change (H B n).map u ≫ (H B n).map (A.homEquiv P' Q' e') ≫
    (hypercohomology_pushforwardIso j n Q').hom =
      ((H B n).map (A.homEquiv P Q e) ≫ (hypercohomology_pushforwardIso j n Q).hom) ≫ (H S n).map v
  rw [← Functor.map_comp_assoc, he, Functor.map_comp, Category.assoc,
    hypercohomology_pushforwardIso_naturality j, Category.assoc]

/-- The lower direct image on the compact base restricts to the lower
direct image on the smooth open. -/
def restrictionOfLowerIso (q : ℤ) {P : D B} {Q : D S} (e : (R G).obj P ≅ Q) :
    (R G).obj (low q P) ≅ low q Q :=
  rightDerivedExactTruncLEIso G P q ≪≫ ((t S).truncLE q).mapIso e

private theorem restrictionOfLowerIso_inclusion (q : ℤ) {P : D B} {Q : D S}
    (e : (R G).obj P ≅ Q) :
    (restrictionOfLowerIso G q e).hom ≫ incl q Q = (R G).map (incl q P) ≫ e.hom := by
  let K := ((t S).truncLE q).map e.hom
  let v := rightDerivedExactTruncLEIso G P q
  have hn : K ≫ incl q Q = incl q ((R G).obj P) ≫ e.hom := ((t S).truncLEι q).naturality e.hom
  change (v.hom ≫ K) ≫ incl q Q = _
  rw [Category.assoc, hn, ← Category.assoc, rightDerivedExactTruncLEIso_hom_comp_ι]

/-- The parabolic term of an object placed in degree `q` uses the same
truncation bound before taking degree `n` hypercohomology. -/
def parabolicLayerInclusion (q n : ℤ) (K : D S) :
    (H B n).obj (low q ((J j).obj K)) ⟶ (H S n).obj K :=
  (H B n).map (incl q ((J j).obj K)) ≫ (hypercohomology_pushforwardIso j n K).hom

/-- The map from the compact lower truncation to the extended open layer
is obtained by adjunction from restriction followed by the layer map. -/
def compactLowerToParabolic (q : ℤ) {P : D B} {Q K : D S} (e : (R G).obj P ≅ Q)
    (layer : low q Q ⟶ K) : low q P ⟶ low q ((J j).obj K) :=
  (t B).liftTruncLE ((a j G adj).homEquiv (low q P) K
    ((restrictionOfLowerIso G q e).hom ≫ layer)) q

/-- Compatibility with the actual restriction of the lower truncation. -/
theorem compactLowerToParabolic_restrict (q n : ℤ) {P : D B} {Q K : D S}
    (e : (R G).obj P ≅ Q) (layer : low q Q ⟶ K) :
    (H B n).map (compactLowerToParabolic j G adj q e layer) ≫ parabolicLayerInclusion j q n K =
      derivedRestriction j G adj n (restrictionOfLowerIso G q e).hom ≫ (H S n).map layer := by
  let E := restrictionOfLowerIso G q e
  let m := (a j G adj).homEquiv (low q P) K (E.hom ≫ layer)
  let b := (t B).liftTruncLE m q
  have hB : b ≫ incl q ((J j).obj K) = m := (t B).liftTruncLE_ι _ _
  change (H B n).map b ≫ (H B n).map (incl q ((J j).obj K)) ≫
    (hypercohomology_pushforwardIso j n K).hom =
    ((H B n).map ((a j G adj).homEquiv (low q P) (low q Q) E.hom) ≫
      (hypercohomology_pushforwardIso j n (low q Q)).hom) ≫ (H S n).map layer
  rw [← Functor.map_comp_assoc, hB]
  simp only [m, (a j G adj).homEquiv_naturality_right, Functor.map_comp, Category.assoc]
  rw [hypercohomology_pushforwardIso_naturality j]

/-- Every compact lower-truncation class restricts in the open layer
to a parabolic class. -/
theorem compactLowerLeray_mem_parabolicLayer (q n : ℤ) {P : D B} {Q K : D S}
    (e : (R G).obj P ≅ Q) (layer : low q Q ⟶ K)
    (z : (H B n).obj (low q P)) :
    (H S n).map layer (derivedRestriction j G adj n (restrictionOfLowerIso G q e).hom z) ∈
      (parabolicLayerInclusion j q n K).hom.range :=
  ⟨(H B n).map (compactLowerToParabolic j G adj q e layer) z,
    ConcreteCategory.congr_hom (compactLowerToParabolic_restrict j G adj q n e layer) z⟩

/-- A compact class whose open restriction lies in the lower Leray term
maps into the parabolic subgroup of every layer of that term. The only
compact splitting used is a retraction of the single truncation inclusion.
The hypothesis on the open restriction is needed only as an isomorphism
of actual derived direct images. -/
theorem compactLerayClass_mem_parabolicLayer (q n : ℤ) {P : D B} {Q K : D S}
    (e : (R G).obj P ≅ Q) (r : P ⟶ low q P) (hr : incl q P ≫ r = 𝟙 _)
    (layer : low q Q ⟶ K)
    (x : (H B n).obj P) (y : (H S n).obj (low q Q))
    (hy : derivedRestriction j G adj n e.hom x = (H S n).map (incl q Q) y) :
    (H S n).map layer y ∈ (parabolicLayerInclusion j q n K).hom.range := by
  let E := restrictionOfLowerIso G q e
  let E' := derivedRestriction j G adj n E.hom
  let RS := derivedRestriction j G adj n e.hom
  let u : low q P ⟶ P := incl q P
  let v : low q Q ⟶ Q := incl q Q
  let v' : Q ⟶ low q Q := e.inv ≫ (R G).map r ≫ E.hom
  have h' : (R G).map u ≫ e.hom = E.hom ≫ v := (restrictionOfLowerIso_inclusion G q e).symm
  have h'' : (R G).map r ≫ E.hom = e.hom ≫ v' := by simp [v']
  have hh : v ≫ v' = 𝟙 _ := by
    apply (cancel_epi E.hom).mp
    rw [← Category.assoc, ← h']
    simp only [v', Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, hr, (R G).map_id]
    simp only [Category.id_comp, Category.comp_id]
  have hN := derivedRestriction_naturality j G adj n e.hom E.hom r v' h''
  have hY : E' ((H B n).map r x) = y := by
    have he := ConcreteCategory.congr_hom hN x
    change E' ((H B n).map r x) = (H S n).map v' (RS x) at he
    rw [he, hy, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hh]
    exact ConcreteCategory.congr_hom ((H S n).map_id _) y
  rw [← hY]
  exact compactLowerLeray_mem_parabolicLayer j G adj q n e layer ((H B n).map r x)


theorem compactLowerLeray_restriction_compatible (q n : ℤ) {P : D B} {Q : D S}
    (e : (R G).obj P ≅ Q) (z : (H B n).obj (low q P)) :
    derivedRestriction j G adj n e.hom ((H B n).map (incl q P) z) =
      (H S n).map (incl q Q)
        (derivedRestriction j G adj n (restrictionOfLowerIso G q e).hom z) := by
  let E := restrictionOfLowerIso G q e
  have hn := derivedRestriction_naturality j G adj n E.hom e.hom
    (incl q P) (incl q Q) (restrictionOfLowerIso_inclusion G q e).symm
  exact ConcreteCategory.congr_hom hn z

/-- When the compact lower map surjects in hypercohomology, each parabolic
class has a compact lift with the prescribed restriction in the open layer. -/
theorem compactLeray_lifts_parabolicLayer (q n : ℤ) {P : D B} {Q K : D S}
    (e : (R G).obj P ≅ Q) (layer : low q Q ⟶ K)
    (hSurj : Function.Surjective ((H B n).map (compactLowerToParabolic j G adj q e layer)).hom)
    (y : (H S n).obj K) (hy : y ∈ (parabolicLayerInclusion j q n K).hom.range) :
    ∃ (z : (H B n).obj P) (w : (H S n).obj (low q Q)),
      derivedRestriction j G adj n e.hom z = (H S n).map (incl q Q) w ∧
      (H S n).map layer w = y := by
  obtain ⟨v, hv⟩ := hy
  obtain ⟨u, hu⟩ := hSurj v
  let w := derivedRestriction j G adj n (restrictionOfLowerIso G q e).hom u
  refine ⟨(H B n).map (incl q P) u, w, compactLowerLeray_restriction_compatible j G adj q n e u, ?_⟩
  have h := ConcreteCategory.congr_hom (compactLowerToParabolic_restrict j G adj q n e layer) u
  change parabolicLayerInclusion j q n K ((H B n).map (compactLowerToParabolic j G adj q e layer) u) =
    (H S n).map layer w at h
  rw [show (H B n).map (compactLowerToParabolic j G adj q e layer) u = v from hu] at h
  exact h.symm.trans hv

/-- A single compact lower lift suffices to identify a prescribed open
Leray class as parabolic, as long as the open lower arrow is injective. -/
theorem compactLerayClass_mem_parabolicLayer_of_compactLift (q n : ℤ) {P : D B} {Q K : D S}
    (e : (R G).obj P ≅ Q) (layer : low q Q ⟶ K)
    (x : (H B n).obj P) (z : (H B n).obj (low q P))
    (hz : (H B n).map (incl q P) z = x)
    (y : (H S n).obj (low q Q))
    (hy : derivedRestriction j G adj n e.hom x = (H S n).map (incl q Q) y)
    (hOpen : Function.Injective ((H S n).map (incl q Q))) :
    (H S n).map layer y ∈ (parabolicLayerInclusion j q n K).hom.range := by
  have h₀ := compactLowerLeray_restriction_compatible j G adj q n e z
  rw [hz, hy] at h₀
  rw [hOpen h₀]
  exact compactLowerLeray_mem_parabolicLayer j G adj q n e layer z


private theorem exists_compactLowerLift_of_zeroCompactEdge {X : TopCat.{0}} (f : X ⟶ B)
    (x : (H B 5).obj (directImageConstant f))
    (hx : lerayEdge f 5 ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom x) = 0) :
    ∃ z : (H B 5).obj (low 4 (directImageConstant f)),
      (H B 5).map (incl 4 (directImageConstant f)) z = x := by
  let ef := hypercohomology_pushforwardIso f 5 (constantRationalComplex X)
  have hrange : ef.hom x ∈ LinearMap.range (lerayStepOne f 5).hom := by
    rw [lerayStepOne_range_eq_ker_edge]
    exact hx
  obtain ⟨z, hz⟩ := hrange
  exact ⟨z, (ConcreteCategory.bijective_of_isIso ef.hom).injective hz⟩

/-- A native compact class with zero degree-five edge gives its open
lower class and a parabolic lift of the open coefficient layer. -/
theorem compactLerayClass_exists_parabolicLayer_of_zeroCompactEdge {X Y : TopCat.{0}}
    (f : X ⟶ B) (g : Y ⟶ S) {K : D S}
    (e : (R G).obj (directImageConstant f) ≅ directImageConstant g)
    (layer : low 4 (directImageConstant g) ⟶ K)
    (x : (H B 5).obj (directImageConstant f))
    (hx : lerayEdge f 5 ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom x) = 0) :
    ∃ y : (H S 5).obj (low 4 (directImageConstant g)),
      derivedRestriction j G adj 5 e.hom x = (H S 5).map (incl 4 (directImageConstant g)) y ∧
      (H S 5).map layer y ∈ (parabolicLayerInclusion j 4 5 K).hom.range := by
  obtain ⟨z, hz⟩ := exists_compactLowerLift_of_zeroCompactEdge f x hx
  refine ⟨derivedRestriction j G adj 5 (restrictionOfLowerIso G 4 e).hom z, ?_,
    compactLowerLeray_mem_parabolicLayer j G adj 4 5 e layer z⟩
  rw [← hz]
  exact compactLowerLeray_restriction_compatible j G adj 4 5 e z

/-- For native direct images, the vanishing compact degree-five edge supplies
the individual lower lift. This uses the truncation triangle, with no
retraction of the compact direct image. -/
theorem compactLerayClass_mem_parabolicLayer_of_zeroCompactEdge {X Y : TopCat.{0}}
    (f : X ⟶ B) (g : Y ⟶ S) {K : D S}
    (e : (R G).obj (directImageConstant f) ≅ directImageConstant g)
    (layer : low 4 (directImageConstant g) ⟶ K)
    (x : (H B 5).obj (directImageConstant f))
    (hx : lerayEdge f 5 ((hypercohomology_pushforwardIso f 5 (constantRationalComplex X)).hom x) = 0)
    (y : (H S 5).obj (low 4 (directImageConstant g)))
    (hy : derivedRestriction j G adj 5 e.hom x = (H S 5).map (incl 4 (directImageConstant g)) y) :
    (H S 5).map layer y ∈ (parabolicLayerInclusion j 4 5 K).hom.range := by
  let eg := hypercohomology_pushforwardIso g 5 (constantRationalComplex Y)
  obtain ⟨z, hcompact⟩ := exists_compactLowerLift_of_zeroCompactEdge f x hx
  have hOpen : Function.Injective ((H S 5).map (incl 4 (directImageConstant g))) := by
    intro s t hst
    apply lerayStepOne_injective g 5
    change eg.hom ((H S 5).map (incl 4 (directImageConstant g)) s) =
      eg.hom ((H S 5).map (incl 4 (directImageConstant g)) t)
    exact congrArg (fun k => eg.hom k) hst
  exact compactLerayClass_mem_parabolicLayer_of_compactLift j G adj 4 5
    e layer x z hcompact y hy hOpen

#print axioms compactLerayClass_mem_parabolicLayer_of_compactLift
#print axioms compactLerayClass_exists_parabolicLayer_of_zeroCompactEdge
#print axioms compactLerayClass_mem_parabolicLayer_of_zeroCompactEdge
#print axioms compactLerayClass_mem_parabolicLayer
#print axioms compactLeray_lifts_parabolicLayer

end

end MumfordUpstream.CurveCompactParabolicLeray
