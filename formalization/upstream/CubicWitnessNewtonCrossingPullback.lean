import MumfordUpstream.CubicWitnessFullBoundaryResidue
import MumfordUpstream.AffineEtaleOverlap

/-! Pullback of the actual Newton affine crossing to any étale affine
comparison chart at the same complex point. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

theorem exists_affineCrossingPullback_at_newtonPoint (k : Fin 29) (P : ChartPolynomials)
    (y : Fin 5 → ℂ) (h : EtaleBoundaryCoordinates y P)
    {S : CommRingCat.{0}} (v : CommRingCat.of ChartPolynomials ⟶ S) [Etale (Spec.map v)]
    (η : S →+* ℂ) (hη : η.comp v.hom = eval y) :
    ∃ (U : CommRingCat.{0}) (u : S ⟶ U) (_ : Algebra ℂ U) (n : ℕ)
      (c : AffineCrossingData U (BoundaryChartIndices y n)),
      IsOpenImmersion (Spec.map u) ∧
      Spec.map (CommRingCat.ofHom η) (IsLocalRing.closedPoint ℂ) ∈ Set.range (Spec.map u) ∧
      c.g = u.hom (v.hom P) ∧ c.t = u.hom (v.hom (chartExceptionalEquation k)) ∧
      ∀ x : ℂ, u.hom (v.hom (C x)) = algebraMap ℂ U x := by
  obtain ⟨T,_,_,n,φ,c,α,hOpen,hφℂ,hG,hE,hα⟩ := etaleBoundaryCoordinates_fullBoundary k y P h
  let j : Spec (.of T) ⟶ Spec (.of ChartPolynomials) := Spec.map (CommRingCat.ofHom φ)
  let p : Spec (.of ℂ) ⟶ Spec S := Spec.map (CommRingCat.ofHom η)
  let q : Spec (.of ℂ) ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom α)
  have hpq : p ≫ Spec.map v = q ≫ j := by
    change Spec.map (CommRingCat.ofHom η) ≫ Spec.map v =
      Spec.map (CommRingCat.ofHom α) ≫ Spec.map (CommRingCat.ofHom φ)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (DFunLike.congr_fun hη r).trans (hα r).symm
  let w := p (IsLocalRing.closedPoint ℂ)
  have hw : (Spec.map v) w ∈ Set.range j :=
    ⟨q (IsLocalRing.closedPoint ℂ), congrArg (fun a : Spec (.of ℂ) ⟶ Spec (.of ChartPolynomials) =>
      a (IsLocalRing.closedPoint ℂ)) hpq.symm⟩
  let : IsOpenImmersion j := hOpen
  obtain ⟨U,e,u,s,he,hw',hU,hT,hEu,hEs⟩ := exists_affine_etale_overlap (𝟙 (Spec S)) (Spec.map v)
    (𝟙 (Spec S)) j (w := w) (by exact ⟨w,rfl⟩) hw
  have heU : e = Spec.map u := by simpa only [Category.comp_id] using hEu
  have hComm : v ≫ u = CommRingCat.ofHom φ ≫ s := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← heU]
    exact hEs
  have hEq (r : ChartPolynomials) : u.hom (v.hom r) = s.hom (φ r) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hComm) r
  let : Algebra T U := s.hom.toAlgebra
  let : Algebra ℂ U := (s.hom.comp (algebraMap ℂ T)).toAlgebra
  let : IsScalarTower ℂ T U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra.Etale T U := ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := s)).mp hT).toAlgebra
  let d := c.etaleBaseChange (B := U)
  refine ⟨U,u,inferInstance,n,d,heU ▸ he,heU ▸ hw',?_,?_,?_⟩
  · change s.hom c.g = _
    rw [hG,hEq]
  · change s.hom c.t = _
    rw [hE,hEq]
  · intro x
    rw [hEq,hφℂ]
    rfl

#print axioms exists_affineCrossingPullback_at_newtonPoint

end
end MumfordUpstream.CubicAmbientTopology
