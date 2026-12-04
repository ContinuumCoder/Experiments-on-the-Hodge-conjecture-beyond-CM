import MumfordUpstream.RationalBettiOpenSquare
import MumfordUpstream.RationalOpenSheafification

/-! Restrict the actual Betti-cohomology presheaves to a Cartesian open
rectangle. The comparisons commute with maps between families. -/

namespace MumfordUpstream.RationalBettiCartesianOpen

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite
open Mumford.FiberBettiStalk
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.RationalOpenSheafification MumfordUpstream.RationalBettiOpenSquare
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := ModuleCat.{0} ℚ
private abbrev J (S : TopCat.{0}) := Opens.grothendieckTopology S
private abbrev sh (S : TopCat.{0}) := presheafToSheaf (J S) R

local instance rationalCartesianOpenSheafify (S : TopCat.{0}) : HasSheafify (J S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

/-- An actual inverse-image map for a morphism of two families over
the same base. -/
def familyOpenMap {X Z S : TopCat.{0}} (i : Z ⟶ X) (f : X ⟶ S) (k : Z ⟶ S)
    (h : i ≫ f = k) (V : Opens S) :
    TopCat.of ((Opens.map k).obj V) ⟶ TopCat.of ((Opens.map f).obj V) :=
  TopCat.ofHom ⟨fun z => ⟨i z.1, show f (i z.1) ∈ V from
    (ConcreteCategory.congr_hom h z.1).symm ▸ z.2⟩,
    (i.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def bettiFamilyMap {X Z S : TopCat.{0}} (i : Z ⟶ X) (f : X ⟶ S) (k : Z ⟶ S)
    (h : i ≫ f = k) (n : ℕ) : fiberBettiPresheaf f n ⟶ fiberBettiPresheaf k n where
  app V := Functor.singularCohomologyPullback Q (familyOpenMap i f k h V.unop) n
  naturality V W m := by
    let a := familyOpenMap i f k h V.unop
    let b := familyOpenMap i f k h W.unop
    let c := (Opens.toTopCat X).map ((Opens.map f).map m.unop)
    let d := (Opens.toTopCat Z).map ((Opens.map k).map m.unop)
    change Functor.singularCohomologyPullback Q c n ≫ Functor.singularCohomologyPullback Q b n =
      Functor.singularCohomologyPullback Q a n ≫ Functor.singularCohomologyPullback Q d n
    rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp]
    congr 1

theorem bettiFamilyMap_eq_sourceRestriction {X Z S : TopCat.{0}} (i : Z ⟶ X) (f : X ⟶ S)
    (k : Z ⟶ S) (h : i ≫ f = k) (n : ℕ) :
    bettiFamilyMap i f k h n = bettiSourceRestriction i f n ≫
      eqToHom (congrArg (fun v => fiberBettiPresheaf v n) h) := by
  subst k
  rw [eqToHom_refl,Category.comp_id]
  rfl

section Cartesian

variable {X X' S S' : TopCat.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
  (a : X' ⟶ X) {b : S' ⟶ S} (hb : IsOpenEmbedding b)
  (c : a ≫ f = f' ≫ b)

private abbrev biggerOpen (V : Opens S') := (Opens.map f).obj (hb.functor.obj V)
private abbrev smallerOpen (V : Opens S') := (Opens.map f').obj V

def cartesianOpenMap (V : Opens S') :
    TopCat.of (smallerOpen (f' := f') V) ⟶ TopCat.of (biggerOpen (f := f) hb V) :=
  TopCat.ofHom ⟨fun x => ⟨a x.1, show f (a x.1) ∈ b '' V from
    ⟨f' x.1,x.2,(ConcreteCategory.congr_hom c x.1).symm⟩⟩,
    (a.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

variable (ha : IsEmbedding a) (hRange : range a = f ⁻¹' range b)

include ha hRange in
private def cartesianOpenIso (V : Opens S') :
    TopCat.of (smallerOpen (f' := f') V) ≅ TopCat.of (biggerOpen (f := f) hb V) := by
  let j := cartesianOpenMap a hb c V
  have he : IsEmbedding j := by
    apply (IsEmbedding.of_comp_iff (g := Subtype.val) IsEmbedding.subtypeVal).mp
    exact ha.comp IsEmbedding.subtypeVal
  have hSurj : Function.Surjective j := by
    intro z
    obtain ⟨s,hs,hz⟩ := z.2
    have hfz : z.val ∈ range a := by rw [hRange]; exact ⟨s,hz⟩
    obtain ⟨x,hx⟩ := hfz
    have hc := ConcreteCategory.congr_hom c x
    change f (a x) = b (f' x) at hc
    have hxV : f' x ∈ V :=
      (hb.injective (hc.symm.trans ((congrArg f.hom hx).trans hz.symm))).symm ▸ hs
    exact ⟨⟨x,hxV⟩,Subtype.ext hx⟩
  exact TopCat.isoOfHomeo (he.toHomeomorphOfSurjective hSurj)

include ha hRange in
/-- Restriction of the Betti presheaf is computed by the actual smaller
family. Each component is induced by a homeomorphism of inverse images. -/
def cartesianBettiPresheafIso (n : ℕ) :
    (openPresheafRestriction hb).obj (fiberBettiPresheaf f n) ≅ fiberBettiPresheaf f' n :=
  NatIso.ofComponents (fun V =>
    (Functor.singularCohomologyFunctor Q n).mapIso (cartesianOpenIso a hb c ha hRange V.unop).op)
    (by
      intro V W m
      let A := (Opens.toTopCat X).map ((Opens.map f).map (hb.functor.map m.unop))
      let B := (Opens.toTopCat X').map ((Opens.map f').map m.unop)
      change Functor.singularCohomologyPullback Q A n ≫ Functor.singularCohomologyPullback Q
        (cartesianOpenMap a hb c W.unop) n = Functor.singularCohomologyPullback Q
          (cartesianOpenMap a hb c V.unop) n ≫ Functor.singularCohomologyPullback Q B n
      rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp]
      congr 1)

include ha hRange in
def cartesianBettiSheafIso (n : ℕ) :
    (rationalOpenPullback hb).obj ((sh S).obj (fiberBettiPresheaf f n)) ≅
      (sh S').obj (fiberBettiPresheaf f' n) :=
  ((openSheafificationIso hb).app (fiberBettiPresheaf f n)).symm ≪≫
    (sh S').mapIso (cartesianBettiPresheafIso a hb c ha hRange n)

end Cartesian

section Naturality

variable {X X' Z Z' S S' : TopCat.{0}}
  {f : X ⟶ S} {f' : X' ⟶ S'} {k : Z ⟶ S} {k' : Z' ⟶ S'}
  (a : X' ⟶ X) (z : Z' ⟶ Z) {b : S' ⟶ S}
  (i : Z ⟶ X) (i' : Z' ⟶ X') (hb : IsOpenEmbedding b)
  (cf : a ≫ f = f' ≫ b) (ck : z ≫ k = k' ≫ b)
  (h : i ≫ f = k) (h' : i' ≫ f' = k') (side : z ≫ i = i' ≫ a)
  (ha : IsEmbedding a) (ha' : IsEmbedding z)
  (hRange : range a = f ⁻¹' range b) (hRange' : range z = k ⁻¹' range b)

include side in
theorem cartesianBettiPresheafIso_naturality (n : ℕ) :
    (openPresheafRestriction hb).map (bettiFamilyMap i f k h n) ≫
      (cartesianBettiPresheafIso z hb ck ha' hRange' n).hom =
    (cartesianBettiPresheafIso a hb cf ha hRange n).hom ≫ bettiFamilyMap i' f' k' h' n := by
  apply NatTrans.ext
  funext V
  change Functor.singularCohomologyPullback Q (familyOpenMap i f k h (hb.functor.obj V.unop)) n ≫
      Functor.singularCohomologyPullback Q (cartesianOpenMap z hb ck V.unop) n =
    Functor.singularCohomologyPullback Q (cartesianOpenMap a hb cf V.unop) n ≫
      Functor.singularCohomologyPullback Q (familyOpenMap i' f' k' h' V.unop) n
  rw [← Functor.singularCohomologyPullback_comp,← Functor.singularCohomologyPullback_comp]
  congr 1
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (ConcreteCategory.congr_hom side x.val)

include side in
theorem cartesianBettiSheafIso_naturality (n : ℕ) :
    (rationalOpenPullback hb).map ((sh S).map (bettiFamilyMap i f k h n)) ≫
      (cartesianBettiSheafIso z hb ck ha' hRange' n).hom =
    (cartesianBettiSheafIso a hb cf ha hRange n).hom ≫ (sh S').map (bettiFamilyMap i' f' k' h' n) := by
  let u := bettiFamilyMap i f k h n
  let v := bettiFamilyMap i' f' k' h' n
  let c₀ := (cartesianBettiPresheafIso a hb cf ha hRange n).hom
  let c₁ := (cartesianBettiPresheafIso z hb ck ha' hRange' n).hom
  let T := openSheafificationIso hb
  have hn : (rationalOpenPullback hb).map ((sh S).map u) ≫ T.inv.app (fiberBettiPresheaf k n) =
      T.inv.app (fiberBettiPresheaf f n) ≫ (sh S').map ((openPresheafRestriction hb).map u) :=
    T.inv.naturality u
  have hp : (openPresheafRestriction hb).map u ≫ c₁ = c₀ ≫ v :=
    cartesianBettiPresheafIso_naturality a z i i' hb cf ck h h' side ha ha' hRange hRange' n
  change (rationalOpenPullback hb).map ((sh S).map u) ≫
      (T.inv.app (fiberBettiPresheaf k n) ≫ (sh S').map c₁) =
    (T.inv.app (fiberBettiPresheaf f n) ≫ (sh S').map c₀) ≫ (sh S').map v
  rw [← Category.assoc, hn]
  simp only [Category.assoc, ← (sh S').map_comp]
  rw [hp]

end Naturality

#print axioms cartesianBettiPresheafIso
#print axioms cartesianBettiPresheafIso_naturality
#print axioms cartesianBettiSheafIso_naturality

end
end MumfordUpstream.RationalBettiCartesianOpen
