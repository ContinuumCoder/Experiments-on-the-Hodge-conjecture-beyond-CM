import OAI.AlgebraicGeometry.ComplexPoints.Analytic.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! A complex point belongs to a closed subscheme precisely when its
underlying scheme point belongs to the closed immersion's range. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem schemeComplexPoints_range_closedImmersion {X Y : Over (Spec (.of ℂ))}
    (i : X ⟶ Y) [IsClosedImmersion i.left] :
    Set.range (schemeComplexPoints.map i) =
      schemeComplexPoints.underlying ⁻¹' Set.range i.left := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨schemeComplexPoints.underlying z, rfl⟩
  · intro hx
    let π := pullback.fst x.left i.left
    have hπ : Set.range π = Set.univ := by
      change Set.range (pullback.fst x.left i.left) = Set.univ
      rw [Scheme.Pullback.range_fst]
      apply Set.eq_univ_of_forall
      intro z
      have hz : z = schemeComplexPoints.basePoint :=
        @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance _ _
      exact hz.symm ▸ hx
    let : Surjective π := ⟨fun z => by
      change z ∈ Set.range π
      rw [hπ]
      exact Set.mem_univ z⟩
    let : IsReduced (Over.mk (𝟙 (Spec (.of ℂ)))).left :=
      inferInstanceAs (IsReduced (Spec (.of ℂ)))
    let : IsIso π := isIso_of_isClosedImmersion_of_surjective π
    let f := inv π ≫ pullback.snd x.left i.left
    have hf : f ≫ i.left = x.left := by
      change (inv π ≫ pullback.snd x.left i.left) ≫ i.left = _
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      simp only [π, IsIso.inv_hom_id, Category.id_comp]
    let z : schemeComplexPoints X := Over.homMk f (by
      rw [← i.w, ← Category.assoc, hf]
      exact x.w)
    exact ⟨z, Over.OverMorphism.ext hf⟩

#print axioms schemeComplexPoints_range_closedImmersion

end

end MumfordUpstream
