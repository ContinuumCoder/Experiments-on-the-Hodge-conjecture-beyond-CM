import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Affine neighbourhoods of a point that lie in two prescribed open
charts of two étale maps. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem exists_affine_etale_overlap {R T : CommRingCat.{0}} {W X Y : Scheme.{0}}
    (a : W ⟶ X) (b : W ⟶ Y) (i : Spec R ⟶ X) (j : Spec T ⟶ Y)
    [Etale a] [Etale b] [IsOpenImmersion i] [IsOpenImmersion j]
    {w : W} (ha : a w ∈ Set.range i) (hb : b w ∈ Set.range j) :
    ∃ (S : CommRingCat.{0}) (e : Spec S ⟶ W) (u : R ⟶ S) (v : T ⟶ S),
      IsOpenImmersion e ∧ w ∈ Set.range e ∧ Etale (Spec.map u) ∧ Etale (Spec.map v) ∧
        e ≫ a = Spec.map u ≫ i ∧ e ≫ b = Spec.map v ≫ j := by
  let W₀ := pullback a i
  let s := pullback.fst a i
  let t := pullback.snd a i
  let W₁ := pullback (s ≫ b) j
  let m := pullback.fst (s ≫ b) j
  let n := pullback.snd (s ≫ b) j
  obtain ⟨w₀, hw₀⟩ : w ∈ Set.range s := by
    change w ∈ Set.range (pullback.fst a i)
    rw [IsOpenImmersion.range_pullbackFst]
    exact ha
  obtain ⟨w₁, hw₁⟩ : w₀ ∈ Set.range m := by
    change w₀ ∈ Set.range (pullback.fst (s ≫ b) j)
    rw [IsOpenImmersion.range_pullbackFst]
    change b (s w₀) ∈ Set.range j
    rwa [hw₀]
  let cover := W₁.affineCover
  let l := cover.idx w₁
  let S := Γ(cover.X l, ⊤)
  let E := (cover.X l).isoSpec
  let c := E.inv ≫ cover.f l
  let e := c ≫ m ≫ s
  obtain ⟨u, hu⟩ := Spec.map_surjective (c ≫ m ≫ t)
  obtain ⟨v, hv⟩ := Spec.map_surjective (c ≫ n)
  have hU : Spec.map u = c ≫ m ≫ t := hu
  have hV : Spec.map v = c ≫ n := hv
  refine ⟨S, e, u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IsOpenImmersion ((E.inv ≫ cover.f l) ≫ m ≫ s)
    infer_instance
  · obtain ⟨w', hw'⟩ := cover.covers w₁
    refine ⟨E.hom w', ?_⟩
    have hE : E.inv (E.hom w') = w' := by
      change ((E.hom ≫ E.inv) w') = w'
      rw [E.hom_inv_id]
      rfl
    change s (m (cover.f l (E.inv (E.hom w')))) = w
    rw [hE, hw', hw₁, hw₀]
  · rw [hU]
    change Etale ((E.inv ≫ cover.f l) ≫ m ≫ t)
    infer_instance
  · rw [hV]
    change Etale ((E.inv ≫ cover.f l) ≫ n)
    infer_instance
  · rw [hU]
    change (c ≫ m ≫ s) ≫ a = (c ≫ m ≫ t) ≫ i
    simp only [Category.assoc]
    rw [pullback.condition]
  · rw [hV]
    change (c ≫ m ≫ s) ≫ b = (c ≫ n) ≫ j
    simp only [Category.assoc]
    rw [← Category.assoc m s, Category.assoc]
    exact congrArg (c ≫ ·) (pullback.condition (f := s ≫ b) (g := j))

#print axioms exists_affine_etale_overlap

end

end MumfordUpstream
