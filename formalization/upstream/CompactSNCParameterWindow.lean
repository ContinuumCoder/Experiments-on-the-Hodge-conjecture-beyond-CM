import MumfordUpstream.CompactSNCAffineStrata
import MumfordUpstream.AffineSmoothParameterWindow

/-! The algebraic parameter on an affine normal crossings window is
smooth on the actual deepest stratum over the smooth target open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti
open MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {A B : CS} {W : Variety} {i : A ⟶ W.toOver} (D : CompactSNCBoundary W i)
variable {P : Type} [CommRing P] [Algebra ℂ P]

theorem CompactSNCBoundary.deepest_affine_parameterHom_smooth
    (f : W.toOver ⟶ B) (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left]
    (V : B.left.Opens) (U : W.carrier.affineOpens)
    (hU : U.1 ≤ f.left ⁻¹ᵁ V)
    (s : Finset (Fin D.count)) (hs : s.Nonempty) (k : Fin (D.intersections s hs).count)
    (hRange : (U.1 : Set W.carrier) ∩ range (divisorIntersectionIdeal D.component D.inclusion s).subschemeι ⊆
      range ((D.intersections s hs).inclusion k ≫
        (divisorIntersectionIdeal D.component D.inclusion s).subschemeι))
    (a : P →ₐ[ℂ] Γ(W.toOver.left,U.1))
    (ha : affineAlgHomOverSpecEquiv ℂ P Γ(W.toOver.left,U.1) a ≫ b =
      schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2 ≫ f)
    (hS : let L := D.intersections s hs
      let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
        (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion s).subschemeι) (L.overBase k)
      Smooth ((π ≫ f).left ∣_ V)) :
    let I := ⨆ a : {a // a ∈ s}, D.affineComponentIdeal U a.1
    ((Ideal.Quotient.mkₐ ℂ I).comp a).toRingHom.Smooth := by
  let L := D.intersections s hs
  let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
    (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion s).subschemeι) (L.overBase k)
  let R := Γ(W.toOver.left,U.1)
  let I := ⨆ a : {a // a ∈ s}, D.affineComponentIdeal U a.1
  let q := Ideal.Quotient.mkₐ ℂ I
  let c := schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2
  let q' := affineAlgHomOverSpecEquiv ℂ R (R ⧸ I) q
  obtain ⟨v,hv,hEq⟩ := D.affineIntersection_openImmersion U s hs k hRange
  let : IsOpenImmersion v.left := hv
  have hEq₀ : v ≫ π = q' ≫ c := hEq
  have hEq' : v.left ≫ π.left = q'.left ≫ c.left := congrArg Over.Hom.left hEq
  have hLanding : range v.left ⊆ ((π ≫ f).left ⁻¹ᵁ V : Set (L.piece k).toOver.left) := by
    rintro _ ⟨z,rfl⟩
    have hz : c.left (q'.left z) ∈ U.1 := U.2.range_fromSpec.le ⟨q'.left z,rfl⟩
    have hz' : π.left (v.left z) = c.left (q'.left z) :=
      congrArg (fun g : (affineSchemeOver ℂ (R ⧸ I)).left ⟶ W.carrier => g z) hEq'
    change f.left (π.left (v.left z)) ∈ V
    exact hz'.symm ▸ hU hz
  have hSm : Smooth (v ≫ π ≫ f).left :=
    smooth_comp_open_landing_in_restriction (π ≫ f).left v.left V hS hLanding
  have hOver : affineAlgHomOverSpecEquiv ℂ P (R ⧸ I) (q.comp a) ≫ b = v ≫ π ≫ f := by
    have hComp : affineAlgHomOverSpecEquiv ℂ P (R ⧸ I) (q.comp a) =
        q' ≫ affineAlgHomOverSpecEquiv ℂ P R a := by
      apply Over.OverMorphism.ext
      simp only [q', Over.comp_left, affineAlgHomOverSpecEquiv_left]
      rw [← Spec.map_comp]
      rfl
    rw [hComp,Category.assoc,ha]
    change q' ≫ c ≫ f = v ≫ π ≫ f
    rw [← Category.assoc, ← Category.assoc, hEq₀]
  exact affineWindow_parameterHom_smooth (v ≫ π ≫ f) b (q.comp a) hOver hSm

#print axioms CompactSNCBoundary.deepest_affine_parameterHom_smooth

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
