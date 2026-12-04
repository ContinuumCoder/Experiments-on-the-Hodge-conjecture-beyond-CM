import MumfordUpstream.PeriodIntervalChainNaturality
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportOpen

/-! A neighbourhood of a lifted interval that is preserved by its
deck map carries the actual closed difference class. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {X : TopCat}

theorem periodEdgeDifference_in_open_image (U : Opens X)
    (a : TopCat.I ⟶ X) (d : X ⟶ X)
    (ha : ∀ s, a s ∈ U) (hd : ∀ x ∈ U, d x ∈ U)
    (h₀ : d (a 0) = a 0) (h₁ : d (a 1) = a 1) :
    ∃ c : (Evaluation.singularScalarChains (R := K) (TopCat.of U)).homology 1,
      singularHomologyPushforward (R := K) (Opens.inclusion' (X := X) U) 1 c =
        ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := K) a d h₀ h₁) := by
  let i := Opens.inclusion' (X := X) U
  let b : TopCat.I ⟶ TopCat.of U := TopCat.ofHom ⟨fun s => ⟨a s,ha s⟩,
    a.hom.continuous.subtype_mk _⟩
  let e : TopCat.of U ⟶ TopCat.of U := TopCat.ofHom ⟨fun x => ⟨d x.val,hd x.val x.property⟩,
    (d.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hE : e ≫ i = i ≫ d := rfl
  have ha' : b ≫ i = a := rfl
  have hB₀ : e (b 0) = b 0 := Subtype.ext h₀
  have hB₁ : e (b 1) = b 1 := Subtype.ext h₁
  have hE₀ : d ((b ≫ i) 0) = (b ≫ i) 0 := by rw [ha']; exact h₀
  have hE₁ : d ((b ≫ i) 1) = (b ≫ i) 1 := by rw [ha']; exact h₁
  refine ⟨ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := K) b e hB₀ hB₁),?_⟩
  have h := periodEdgeDifference_pushforward (K := K) b e d i hE hB₀ hB₁ hE₀ hE₁
  exact h

/-- The two paths themselves suffice to carry the difference class in an
open subset. This allows a small transverse cut in one carrying open. -/
theorem periodEdgeDifference_in_open_image_of_both_paths (U : Opens X)
    (a : TopCat.I ⟶ X) (d : X ⟶ X)
    (ha : ∀ s, a s ∈ U) (hda : ∀ s, d (a s) ∈ U)
    (h₀ : d (a 0) = a 0) (h₁ : d (a 1) = a 1) :
    ∃ c : (Evaluation.singularScalarChains (R := K) (TopCat.of U)).homology 1,
      singularHomologyPushforward (R := K) (Opens.inclusion' (X := X) U) 1 c =
        ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := K) a d h₀ h₁) := by
  let i := Opens.inclusion' (X := X) U
  let P : TopCat.I ⟶ TopCat.of U := TopCat.ofHom ⟨fun s => ⟨a s,ha s⟩,
    a.hom.continuous.subtype_mk _⟩
  let Q : TopCat.I ⟶ TopCat.of U := TopCat.ofHom ⟨fun s => ⟨d (a s),hda s⟩,
    (d.hom.continuous.comp a.hom.continuous).subtype_mk _⟩
  have hQ₀ : Q 0 = P 0 := Subtype.ext h₀
  have hQ₁ : Q 1 = P 1 := Subtype.ext h₁
  let z := periodPathsDifference (R := K) P Q hQ₀ hQ₁
  refine ⟨ChainRepresentatives.chainClass _ 1 z,?_⟩
  refine (singularHomologyPushforward_class (R := K) i 1 z).trans ?_
  apply congrArg (ChainRepresentatives.chainClass _ 1)
  apply Subtype.ext
  change (singularScalarChainMap (R := K) i).f 1 (periodEdge (R := K) Q - periodEdge (R := K) P) =
    periodEdge (R := K) (a ≫ d) - periodEdge (R := K) a
  rw [map_sub,periodEdge_pushforward,periodEdge_pushforward]
  rfl

#print axioms periodEdgeDifference_in_open_image
#print axioms periodEdgeDifference_in_open_image_of_both_paths

end

end MumfordUpstream
