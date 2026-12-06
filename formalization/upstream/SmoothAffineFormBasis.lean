import OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! Actual smooth complex schemes have a basis of affine opens on which
the module of differentials is free. -/

namespace MumfordUpstream.SmoothAffineFormBasis

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

theorem exists_affineFree_differentials_within
    (Y : Over complexBase) [Smooth Y.hom] (V : Y.left.Opens) (x : Y.left) (hx : x ∈ V) :
    ∃ U : Y.left.Opens, U ≤ V ∧ x ∈ U ∧ IsAffineOpen U ∧
      Module.Free Γ(Y.left, U) Ω[Γ(Y.left, U)⁄ℂ] := by
  let f := V.ι ≫ Y.hom
  let : Smooth f := inferInstanceAs (Smooth (V.ι ≫ Y.hom))
  let xV : V := ⟨x,hx⟩
  obtain ⟨W,hWa,S,hSa,hxS,hSW,hs⟩ := Smooth.exists_isStandardSmooth f xV
  have hW : W = ⊤ := by
    apply (IsLocalRing.closedPoint_mem_iff W).mp
    have h : f xV ∈ W := hSW hxS
    rw [Subsingleton.elim (f xV) (IsLocalRing.closedPoint ℂ)] at h
    exact h
  subst W
  let U := V.ι ''ᵁ S
  have hUV : U ≤ V := by
    rintro y ⟨a,_,rfl⟩
    exact a.2
  have hxU : x ∈ U := ⟨xV,hxS,rfl⟩
  have hUa : IsAffineOpen U := hSa.image_of_isOpenImmersion V.ι
  let e := V.ι.appIso S
  let b := Y.hom.appLE ⊤ U (by simp)
  have he : b ≫ e.hom = f.appLE ⊤ S hSW := by
    rw [Scheme.Hom.appIso_hom']
    exact Scheme.Hom.appLE_comp_appLE V.ι Y.hom ⊤ U S _ _
  have hstdb : b.hom.IsStandardSmooth := by
    apply (RingHom.isStandardSmooth_respectsIso.cancel_right_isIso b e.hom).mp
    change (b ≫ e.hom).hom.IsStandardSmooth
    rw [he]
    exact hs
  let c := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
  have hstd : Algebra.IsStandardSmooth ℂ Γ(Y.left, U) :=
    (RingHom.isStandardSmooth_respectsIso.cancel_left_isIso c b).mpr hstdb
  exact ⟨U,hUV,hxU,hUa,inferInstance⟩

#print axioms exists_affineFree_differentials_within

end
end MumfordUpstream.SmoothAffineFormBasis
