import MumfordUpstream.RelativeProjectiveScalarAmpleClass

/-! The actual scalar scheme fibre has the topology of the point fibre,
with the original map to the relative total space. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {X S : Scheme.{0}} (f : X ⟶ S) (b : S ⟶ complexBase)
  (p : schemeComplexPoints (Over.mk b))

private abbrev X₀ := Over.mk (f ≫ b)
private abbrev B := Over.mk b
private abbrev F := Over.mk (pullback.snd f p.left)
private abbrev g : X₀ f b ⟶ B b := Over.homMk f rfl
private abbrev j := relativeProjectiveFibreInclusion f b p.left p.w
private abbrev gTop := schemeComplexPointsFunctor.map (g f b)
private abbrev fibre := {x : schemeComplexPoints (X₀ f b) // gTop f b x = p}

/-- The Cartesian identification is a homeomorphism as soon as the
projective fibre is compact and the total point space is Hausdorff. -/
def relativeScalarFibrePointHomeomorph [CompactSpace (schemeComplexPoints (F f b p))]
    [T2Space (schemeComplexPoints (X₀ f b))] :
    schemeComplexPoints (F f b p) ≃ₜ fibre f b p := by
  let Y := schemeComplexPoints (F f b p)
  let V := fibre f b p
  have hMap (x : Y) : schemeComplexPoints.map (j f b p) x ≫ g f b = p := by
    apply Over.OverMorphism.ext
    change (x.left ≫ pullback.fst f p.left) ≫ f = p.left
    rw [Category.assoc,pullback.condition,← Category.assoc]
    have hx : x.left ≫ pullback.snd f p.left = 𝟙 complexBase := x.w
    exact (congrArg (· ≫ p.left) hx).trans (Category.id_comp _)
  let a (x : Y) : V := ⟨schemeComplexPoints.map (j f b p) x,hMap x⟩
  have hBij : Function.Bijective a := by
    constructor
    · intro x y h
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact congrArg (fun z : V => z.val.left) h
      · exact x.w.trans y.w.symm
    · intro x
      have hx : x.val.left ≫ f = p.left := congrArg Over.Hom.left x.property
      let t := pullback.lift (f := f) (g := p.left) x.val.left (𝟙 complexBase)
        (hx.trans (Category.id_comp p.left).symm)
      have ht : t ≫ pullback.snd f p.left = 𝟙 _ := pullback.lift_snd _ _ _
      let y : Y := Over.homMk t ht
      refine ⟨y,Subtype.ext (Over.OverMorphism.ext ?_)⟩
      exact pullback.lift_fst _ _ _
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a hBij)
    ((schemeComplexPoints.continuous_map (j f b p)).subtype_mk hMap)

theorem relativeScalarFibrePointHomeomorph_val [CompactSpace (schemeComplexPoints (F f b p))]
    [T2Space (schemeComplexPoints (X₀ f b))] (x : schemeComplexPoints (F f b p)) :
    (relativeScalarFibrePointHomeomorph f b p x).val = schemeComplexPoints.map (j f b p) x := rfl

#print axioms relativeScalarFibrePointHomeomorph

end
end MumfordUpstream
