import Mumford.CubicNativePrincipalResidueLift

/-! For a smooth principal divisor with an adapted cotangent frame, the
ordinary form occurring in a logarithmic numerator has zero restriction
to the divisor. Every ordinary form with zero restriction is a logarithmic
numerator. -/

namespace Mumford.Cubic

open KaehlerDifferential Module TensorProduct
open scoped TensorProduct
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι] [LinearOrder ι]

theorem mem_logNumeratorLattice_iff_hypersurfaceRestriction_zero (b : Basis ι A Ω[A⁄K])
    (i : ι) (q : ℕ) (g : A) (hNormal : D K A g = b i) (w : ⋀[A]^q Ω[A⁄K]) :
    w ∈ logNumeratorLattice q g ↔ coefficientExteriorMap K A (hypersurfaceRing g) q w = 0 := by
  let B := hypersurfaceRing g
  let b' := b.baseChange B
  let f := KaehlerDifferential.mapBaseChange K A B
  let θ := toHypersurfaceExterior (K := K) q g w
  have hN : b' i = 1 ⊗ₜ[A] D K A g := by
    rw [hNormal, show b' i = _ from Basis.baseChange_apply B b i]
  have hKer : LinearMap.ker f = Submodule.span B {b' i} := by
    rw [hN]
    exact hypersurface_mapBaseChange_ker (K := K) g
  have hFN : f (b' i) = 0 := by
    exact hKer.ge (Submodule.subset_span (Set.mem_singleton _))
  have hWedge : (toHypersurfaceExterior (K := K) (q+1) g (logNumeratorMap q g w)).val =
      ExteriorAlgebra.ι B (b' i) * θ.val := by
    rw [hN, toHypersurfaceExterior_logNumeratorMap_val]
  have hMap : exteriorPower.map q f θ = coefficientExteriorMap K A B q w :=
    LinearMap.congr_fun (toHypersurfaceExterior_map (K := K) q g) w
  constructor
  · intro hw
    obtain ⟨v,hv⟩ := (mem_logNumeratorLattice q g w).mp hw
    have hw' := (toHypersurfaceExterior_eq_zero_iff b (q+1) g (logNumeratorMap q g w)).mpr
      ⟨v,Subtype.ext hv⟩
    rw [hw'] at hWedge
    rw [← hMap]
    apply Subtype.ext
    rw [exteriorPower.coe_map]
    exact normalWedge_kills_pullback b' i f hFN θ.val hWedge.symm
  · intro hw
    have hv : ExteriorAlgebra.map f θ.val = 0 := by
      rw [← exteriorPower.coe_map, hMap, hw]
      rfl
    have hZero := normalWedge_eq_zero_of_exteriorMap_eq_zero b' i f
      (hypersurface_mapBaseChange_surjective (K := K) g) hKer θ.val hv
    rw [hZero] at hWedge
    have hz : toHypersurfaceExterior (K := K) (q+1) g (logNumeratorMap q g w) = 0 :=
      Subtype.ext hWedge
    obtain ⟨v,hv⟩ := (toHypersurfaceExterior_eq_zero_iff b (q+1) g _).mp hz
    exact (mem_logNumeratorLattice q g w).mpr ⟨v,congrArg Subtype.val hv⟩

theorem principalLogNumerator_hypersurfaceRestriction_exact (b : Basis ι A Ω[A⁄K])
    (i : ι) (q : ℕ) (g : A) (hNormal : D K A g = b i) :
    Function.Exact (logNumeratorLattice (K := K) q g).subtype
      (coefficientExteriorMap K A (hypersurfaceRing g) q) := by
  intro w
  rw [← mem_logNumeratorLattice_iff_hypersurfaceRestriction_zero b i q g hNormal w]
  constructor
  · intro hw
    exact ⟨⟨w,hw⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact u.property

theorem hypersurfaceRestriction_surjective (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g : A) :
    Function.Surjective (coefficientExteriorMap K A (hypersurfaceRing g) q) := by
  intro v
  obtain ⟨θ,hθ⟩ := exteriorPower.map_surjective (n := q)
    (hypersurface_mapBaseChange_surjective (K := K) g) v
  obtain ⟨w,hw⟩ := toHypersurfaceExterior_surjective b q g θ
  refine ⟨w,?_⟩
  rw [← LinearMap.congr_fun (toHypersurfaceExterior_map (K := K) q g) w]
  change exteriorPower.map q (KaehlerDifferential.mapBaseChange K A (hypersurfaceRing g))
    (toHypersurfaceExterior (K := K) q g w) = v
  rw [hw,hθ]

#print axioms mem_logNumeratorLattice_iff_hypersurfaceRestriction_zero
#print axioms principalLogNumerator_hypersurfaceRestriction_exact
#print axioms hypersurfaceRestriction_surjective

end
end Mumford.Cubic
