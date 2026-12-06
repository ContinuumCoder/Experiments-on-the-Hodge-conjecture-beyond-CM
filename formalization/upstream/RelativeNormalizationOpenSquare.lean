import Mathlib.AlgebraicGeometry.Normalization

namespace MumfordUpstream.FiniteCoverCompactification

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Normalizing the base in a scheme already integral over an open
recovers that exact scheme on the open, in a Cartesian square. -/
theorem relativeNormalization_open_square {T S Y : Scheme.{0}}
    (ν : T ⟶ S) [IsIntegralHom ν] (j : S ⟶ Y) [IsOpenImmersion j]
    [QuasiCompact (ν ≫ j)] [QuasiSeparated (ν ≫ j)] :
    IsOpenImmersion (ν ≫ j).toNormalization ∧
      IsPullback ν (ν ≫ j).toNormalization j (ν ≫ j).fromNormalization := by
  let f := ν ≫ j
  have hPb : IsPullback (𝟙 T) ν f j :=
    IsPullback.of_horiz_isIso_mono ⟨by simp [f]⟩
  let e : T ≅ pullback f j := hPb.isoPullback
  let q := pullback.snd f j
  have he : e.hom ≫ q = ν := hPb.isoPullback_hom_snd
  have hq : q = e.inv ≫ ν := by rw [← he, Iso.inv_hom_id_assoc]
  let : IsIntegralHom q := hq.symm ▸ inferInstanceAs (IsIntegralHom (e.inv ≫ ν))
  let w : T ≅ pullback f.fromNormalization j :=
    e ≪≫ asIso q.toNormalization ≪≫ asIso (f.normalizationPullback j)
  have hfst : w.hom ≫ pullback.fst f.fromNormalization j = f.toNormalization := by
    change (e.hom ≫ q.toNormalization ≫ f.normalizationPullback j) ≫
      pullback.fst f.fromNormalization j = f.toNormalization
    calc
      _ = e.hom ≫ (q.toNormalization ≫ f.normalizationPullback j ≫
          pullback.fst f.fromNormalization j) := by simp only [Category.assoc]
      _ = e.hom ≫ pullback.fst f j ≫ f.toNormalization :=
        congrArg (fun a => e.hom ≫ a) (f.toNormalization_normalizationPullback_fst j)
      _ = f.toNormalization := by
        rw [← Category.assoc]
        have hp : e.hom ≫ pullback.fst f j = 𝟙 T := hPb.isoPullback_hom_fst
        rw [hp, Category.id_comp]
  have hsnd : w.hom ≫ pullback.snd f.fromNormalization j = ν := by
    change (e.hom ≫ q.toNormalization ≫ f.normalizationPullback j) ≫
      pullback.snd f.fromNormalization j = ν
    calc
      _ = (e.hom ≫ q.toNormalization) ≫
          f.normalizationPullback j ≫ pullback.snd f.fromNormalization j := by
        simp only [Category.assoc]
      _ = (e.hom ≫ q.toNormalization) ≫ q.fromNormalization :=
        congrArg (fun a => (e.hom ≫ q.toNormalization) ≫ a)
          (f.normalizationPullback_snd j)
      _ = ν := by rw [Category.assoc, q.toNormalization_fromNormalization, he]
  have hCart : IsPullback f.toNormalization ν f.fromNormalization j :=
    IsPullback.of_iso_pullback ⟨f.toNormalization_fromNormalization⟩ w hfst hsnd
  exact ⟨hfst ▸ inferInstanceAs (IsOpenImmersion (w.hom ≫ pullback.fst f.fromNormalization j)),
    hCart.flip⟩

#print axioms relativeNormalization_open_square

end

end MumfordUpstream.FiniteCoverCompactification
