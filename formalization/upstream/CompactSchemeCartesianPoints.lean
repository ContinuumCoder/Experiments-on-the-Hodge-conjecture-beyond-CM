import MumfordUpstream.CartesianFibreCharts
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointClosedMap

/-! An actual proper complex family and a compact base change use the
Cartesian topology on their ordinary complex points. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Limits
open Mumford.FiberBettiStalk
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev CS := Over (Spec (.of ℂ))
private abbrev top := schemeComplexPointsFunctor.obj
private abbrev map {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f

theorem complexPoints_cartesianSquare_of_compact
    {X Y S T : CS} {f : X ⟶ S} {g : Y ⟶ T} {a : Y ⟶ X} {b : T ⟶ S}
    (h : IsPullback a.left g.left f.left b.left)
    [CompactSpace (top Y)] [T2Space (top X)] [T2Space (top T)] :
    Nonempty (CartesianFibreSquare (map f) (map g) (map a) (map b)) := by
  have hw : a ≫ f = g ≫ b := Over.OverMorphism.ext h.w
  have hwTop : map a ≫ map f = map g ≫ map b := by
    rw [← schemeComplexPointsFunctor.map_comp, hw, schemeComplexPointsFunctor.map_comp]
  apply CartesianFibreSquare.of_compact hwTop
  constructor
  · intro p q hpq
    apply Over.OverMorphism.ext
    apply h.hom_ext
    · exact congrArg (fun u : schemeComplexPoints X => u.left)
        (congrArg (fun z => z.val.1) hpq)
    · exact congrArg (fun u : schemeComplexPoints T => u.left)
        (congrArg (fun z => z.val.2) hpq)
  · intro z
    let x := z.val.1
    let t := z.val.2
    have hz : x.left ≫ f.left = t.left ≫ b.left :=
      congrArg Over.Hom.left z.property
    let u := h.lift x.left t.left hz
    have hu : u ≫ Y.hom = 𝟙 _ := by
      rw [← a.w, ← Category.assoc]
      rw [show u ≫ a.left = x.left from h.lift_fst x.left t.left hz]
      exact x.w
    let y : schemeComplexPoints Y := Over.homMk u hu
    refine ⟨y,Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Over.OverMorphism.ext (h.lift_fst x.left t.left hz)
    · exact Over.OverMorphism.ext (h.lift_snd x.left t.left hz)

#print axioms complexPoints_cartesianSquare_of_compact

end

end Mumford.Betti
