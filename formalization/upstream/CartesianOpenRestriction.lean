import MumfordUpstream.CartesianFibreCharts
import MumfordUpstream.RationalDirectImageOpenBaseChange

/-! The Cartesian topology is preserved under compatible restrictions
of both base spaces, with the maps on the actual open inverse images. -/

namespace Mumford.FiberBettiStalk

open CategoryTheory TopologicalSpace
open MumfordUpstream.RationalDirectImageOpenBaseChange

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {X Y S T : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ T}
  {a : Y ⟶ X} {b : T ⟶ S} (w : a ≫ f = g ≫ b) {U : Opens S} {V : Opens T}
  (hVU : V ≤ (Opens.map b).obj U)

abbrev expOpen {X S : TopCat.{0}} (f : X ⟶ S) (U : Opens S) := (Opens.map f).obj U

/-- Restrict the base map with the specified inclusion of its image. -/
def baseMapOnOpens : TopCat.of V ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun t => ⟨b t.val,hVU t.property⟩,
    (b.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Restrict the map of total spaces with the same base inclusion. -/
def totalMapOnOpens : TopCat.of (expOpen g V) ⟶ TopCat.of (expOpen f U) := by
  let hp (y : expOpen g V) : a y.val ∈ expOpen f U := by
    change f (a y.val) ∈ U
    have e : f (a y.val) = b (g y.val) := ConcreteCategory.congr_hom w y.val
    rw [e]
    exact hVU y.property
  exact TopCat.ofHom ⟨fun y => ⟨a y.val,hp y⟩,(a.hom.continuous.comp continuous_subtype_val).subtype_mk hp⟩

theorem mapOnOpens_comm : totalMapOnOpens w hVU ≫ restrictedMap f U =
    restrictedMap g V ≫ baseMapOnOpens hVU := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  exact ConcreteCategory.congr_hom w y.val

private abbrev Match :=
  { z : X × T // f z.1 = b z.2 }
private abbrev MatchOpen :=
  { z : expOpen f U × V // restrictedMap f U z.1 = baseMapOnOpens hVU z.2 }

variable (D : CartesianFibreSquare f g a b)

private def openToMatch (y : expOpen g V) : MatchOpen (f := f) hVU :=
  ⟨(totalMapOnOpens w hVU y, restrictedMap g V y),
    ConcreteCategory.congr_hom (mapOnOpens_comm w hVU) y⟩

private def forgetOpen (z : MatchOpen (f := f) hVU) : Match (f := f) (b := b) :=
  ⟨(z.val.1.val,z.val.2.val),congrArg Subtype.val z.property⟩

private theorem continuous_forgetOpen : Continuous (forgetOpen (f := f) hVU) := by
  exact (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val)).subtype_mk _

private theorem underlying_first (z : Match (f := f) (b := b)) : a (D.points.symm z) = z.val.1 :=
  (D.first _).symm.trans (congrArg (fun p : Match (f := f) (b := b) => p.val.1) (D.points.apply_symm_apply z))

private theorem underlying_second (z : Match (f := f) (b := b)) : g (D.points.symm z) = z.val.2 :=
  (D.second _).symm.trans (congrArg (fun p : Match (f := f) (b := b) => p.val.2) (D.points.apply_symm_apply z))

private def matchToOpen (z : MatchOpen (f := f) hVU) : expOpen g V :=
  ⟨D.points.symm (forgetOpen hVU z),by
    change g (D.points.symm (forgetOpen hVU z)) ∈ V
    rw [underlying_second]
    exact z.val.2.property⟩

def CartesianFibreSquare.restrictOpens : CartesianFibreSquare
    (restrictedMap f U) (restrictedMap g V) (totalMapOnOpens w hVU) (baseMapOnOpens hVU) := by
  refine ⟨⟨⟨openToMatch w hVU,matchToOpen hVU D,?_,?_⟩,?_,?_⟩,fun _ => rfl,fun _ => rfl⟩
  · intro y
    apply Subtype.ext
    change D.points.symm (forgetOpen hVU (openToMatch w hVU y)) = y.val
    apply D.points.injective
    rw [D.points.apply_symm_apply]
    exact Subtype.ext (Prod.ext (D.first y.val).symm (D.second y.val).symm)
  · intro z
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (underlying_first D (forgetOpen hVU z))
    · exact Subtype.ext (underlying_second D (forgetOpen hVU z))
  · exact ((totalMapOnOpens w hVU).hom.continuous.prodMk (restrictedMap g V).hom.continuous).subtype_mk _
  · exact (D.points.symm.continuous.comp (continuous_forgetOpen (f := f) hVU)).subtype_mk _

#print axioms CartesianFibreSquare.restrictOpens

end

end Mumford.FiberBettiStalk
