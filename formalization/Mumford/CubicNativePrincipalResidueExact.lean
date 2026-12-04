import Mumford.CubicNativePrincipalResidueLift

/-! The intrinsic affine residue has exactly the regular numerator
as its kernel, in coordinates adapted to the normal differential. -/

namespace Mumford.Cubic

open KaehlerDifferential Module TensorProduct
open scoped TensorProduct
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι] [LinearOrder ι]

def hypersurfaceRegularNumerator (q : ℕ) (g : A) :
    (⋀[A]^(q+1) Ω[A⁄K]) →ₗ[A] logNumeratorLattice (K := K) (q+1) g :=
  (LinearMap.lsmul A (⋀[A]^(q+1) Ω[A⁄K]) g).codRestrict _
      (fun w => ⟨logNumeratorMap (q+1) g w, (map_smul (logNumeratorMap (q+1) g) g w).symm⟩)

theorem hypersurfaceRegularNumerator_injective (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g : A) (hg : IsRegular g) :
    Function.Injective (hypersurfaceRegularNumerator (K := K) q g) := by
  intro a b' h
  have he : g • a = g • b' := congrArg Subtype.val h
  let c := b.exteriorPower (q+1)
  apply c.repr.injective
  ext s
  have H := congrArg (fun w => c.repr w s) he
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul] at H
  exact hg.left H

theorem hypersurfaceLogResidue_exact (b : Basis ι A Ω[A⁄K]) (i : ι)
    (q : ℕ) (g : A) (hG : D K A g = b i) :
    Function.Exact (hypersurfaceRegularNumerator (K := K) q g) (hypersurfaceLogResidue b i q g) := by
  let B := hypersurfaceRing g
  let b' := b.baseChange B
  let f := KaehlerDifferential.mapBaseChange K A B
  have hN : b' i = 1 ⊗ₜ[A] D K A g := by
    rw [hG,show b' i = _ from Basis.baseChange_apply B b i]
  have hKer : LinearMap.ker f = Submodule.span B {b' i} := by
    rw [hN]
    exact hypersurface_mapBaseChange_ker (K := K) g
  intro w
  constructor
  · intro hZero
    obtain ⟨η,z,hz⟩ := residueRepresentative_exists b i q g hG w.val w.property
    have hRep : logResidueRepresentative q g w.val η := ⟨z,hz⟩
    have hImage : coefficientExteriorMap K A B q η = 0 :=
      (hypersurfaceResidue_of_representative b i q g hG w.val η hRep).symm.trans hZero
    let θ := toHypersurfaceExterior (K := K) q g η
    have hF := LinearMap.congr_fun (toHypersurfaceExterior_map (K := K) q g) η
    have ht : exteriorPower.map q f θ = 0 := hF.trans hImage
    have ht' : ExteriorAlgebra.map f θ.val = 0 := by
      rw [← exteriorPower.coe_map,ht]
      rfl
    have hNw := normalWedge_eq_zero_of_exteriorMap_eq_zero b' i f
      (hypersurface_mapBaseChange_surjective (K := K) g) hKer θ.val ht'
    have hw : toHypersurfaceExterior (K := K) (q+1) g w.val = 0 := by
      apply Subtype.ext
      have hg0 : (algebraMap A B) g = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
      rw [hz,map_add,map_smul,← algebraMap_smul B g (toHypersurfaceExterior (K := K) (q+1) g z),
        hg0,zero_smul,add_zero,toHypersurfaceExterior_logNumeratorMap_val,← hN]
      exact hNw
    obtain ⟨v,hv⟩ := (toHypersurfaceExterior_eq_zero_iff b (q+1) g w.val).mp hw
    exact ⟨v,Subtype.ext hv.symm⟩
  · rintro ⟨v,rfl⟩
    change hypersurfaceResidue b i q g (g • v) = 0
    have hRep : logResidueRepresentative q g (g • v) 0 := ⟨v,by simp⟩
    rw [hypersurfaceResidue_of_representative b i q g hG _ _ hRep,map_zero]

#print axioms hypersurfaceLogResidue_exact
#print axioms hypersurfaceRegularNumerator_injective

end
end Mumford.Cubic
