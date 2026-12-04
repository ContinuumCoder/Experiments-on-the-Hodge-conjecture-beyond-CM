import Mumford.CubicNativePrincipalResidue

/-! An intrinsic logarithmic numerator has a normal residue
representative in ordinary Kähler forms on the affine chart. -/

namespace Mumford.Cubic

open KaehlerDifferential Module TensorProduct
open scoped TensorProduct
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior

noncomputable section
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι] [LinearOrder ι]

private theorem toHypersurfaceExterior_repr (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g : A)
    (x : ⋀[A]^q Ω[A⁄K]) (s : Set.powersetCard ι q) :
    ((b.baseChange (hypersurfaceRing g)).exteriorPower q).repr (toHypersurfaceExterior q g x) s =
      algebraMap A (hypersurfaceRing g) ((b.exteriorPower q).repr x s) := by
  let B := hypersurfaceRing g
  let c := b.exteriorPower q
  let c' := (b.baseChange B).exteriorPower q
  have hBasis (j : Set.powersetCard ι q) : toHypersurfaceExterior q g (c j) = c' j := by
    simp only [c,c',exteriorPower.basis_apply,exteriorPower.ιMulti_family,toHypersurfaceExterior,
      BaseChange.map_mk,TensorProduct.mk_apply]
    congr 1
    funext i
    exact (Basis.baseChange_apply B b _).symm
  have hEq : toHypersurfaceExterior q g x =
      ∑ j, algebraMap A B (c.repr x j) • c' j := by
    calc
      _ = toHypersurfaceExterior q g (∑ j, c.repr x j • c j) :=
        congrArg (toHypersurfaceExterior q g) (c.sum_repr x).symm
      _ = _ := by
        simp only [map_sum,map_smul,hBasis,algebraMap_smul]
  change c'.repr (toHypersurfaceExterior q g x) s = algebraMap A B (c.repr x s)
  rw [hEq]
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,Basis.repr_self,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem toHypersurfaceExterior_surjective (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g : A) :
    Function.Surjective (toHypersurfaceExterior (K := K) q g) := by
  intro w
  let c := (b.baseChange (hypersurfaceRing g)).exteriorPower q
  have h (s : Set.powersetCard ι q) : ∃ a : A, algebraMap A (hypersurfaceRing g) a = c.repr w s :=
    Ideal.Quotient.mk_surjective (c.repr w s)
  choose a ha using h
  refine ⟨∑ s, a s • b.exteriorPower q s,c.repr.injective ?_⟩
  ext s
  change c.repr (toHypersurfaceExterior q g (∑ s, a s • b.exteriorPower q s)) s = c.repr w s
  rw [show c.repr (toHypersurfaceExterior q g (∑ s, a s • b.exteriorPower q s)) s = _ from
    toHypersurfaceExterior_repr b q g _ s]
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,
    Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact ha s

theorem toHypersurfaceExterior_eq_zero_iff (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g : A)
    (w : ⋀[A]^q Ω[A⁄K]) :
    toHypersurfaceExterior q g w = 0 ↔ ∃ z : ⋀[A]^q Ω[A⁄K], w = g • z := by
  let B := hypersurfaceRing g
  let c := b.exteriorPower q
  let c' := (b.baseChange B).exteriorPower q
  constructor
  · intro hw
    have h (s : Set.powersetCard ι q) : ∃ a : A, c.repr w s = g * a := by
      have hh := toHypersurfaceExterior_repr b q g w s
      rw [hw,map_zero,Finsupp.zero_apply] at hh
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh.symm)
    choose a ha using h
    refine ⟨∑ s, a s • c s,c.repr.injective ?_⟩
    ext s
    simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,
      Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact ha s
  · rintro ⟨z,rfl⟩
    have hZero : (algebraMap A B) g = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
    rw [map_smul,← algebraMap_smul B g, hZero,zero_smul]

theorem residueRepresentative_exists (b : Basis ι A Ω[A⁄K]) (i : ι)
    (q : ℕ) (g : A) (hG : D K A g = b i)
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (hw : w ∈ logNumeratorLattice (q+1) g) :
    ∃ η : ⋀[A]^q Ω[A⁄K], logResidueRepresentative q g w η := by
  let B := hypersurfaceRing g
  let b' := b.baseChange B
  let w' := toHypersurfaceExterior (K := K) (q+1) g w
  have hN : b' i = 1 ⊗ₜ[A] D K A g := by
    rw [hG,show b' i = _ from Basis.baseChange_apply B b i]
  have hClosed : ExteriorAlgebra.ι B (b' i) * w'.val = 0 := by
    obtain ⟨v,hv⟩ := (mem_logNumeratorLattice (q+1) g w).mp hw
    have hEq : logNumeratorMap (q+1) g w = g • v := Subtype.ext hv
    rw [hN, ← toHypersurfaceExterior_logNumeratorMap_val (q+1) g w,hEq]
    have hz := (toHypersurfaceExterior_eq_zero_iff b (q+2) g (g • v)).mpr ⟨v,rfl⟩
    rw [hz]
    rfl
  obtain ⟨η,hη⟩ := (toHypersurfaceExterior_surjective b q g)
    (normalContractionDegree b' i q w')
  have hRaw : (toHypersurfaceExterior (K := K) q g η).val = normalContraction b' i w'.val :=
    congrArg Subtype.val hη
  have hWedge : toHypersurfaceExterior (K := K) (q+1) g (w - logNumeratorMap q g η) = 0 := by
    rw [map_sub,sub_eq_zero]
    apply Subtype.ext
    rw [toHypersurfaceExterior_logNumeratorMap_val, ← hN,hRaw]
    exact (normalWedge_closed b' i w'.val hClosed).symm
  obtain ⟨z,hz⟩ := (toHypersurfaceExterior_eq_zero_iff b (q+1) g (w-logNumeratorMap q g η)).mp hWedge
  exact ⟨η,z,(sub_add_cancel w (logNumeratorMap q g η)).symm.trans
    ((congrArg (fun v => v + logNumeratorMap q g η) hz).trans (add_comm _ _))⟩

theorem hypersurfaceResidue_independent_of_basis {ι' : Type*} [Fintype ι'] [LinearOrder ι']
    (b : Basis ι A Ω[A⁄K]) (i : ι) (b' : Basis ι' A Ω[A⁄K]) (i' : ι')
    (q : ℕ) (g : A) (hG : D K A g = b i) (hG' : D K A g = b' i')
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (hw : w ∈ logNumeratorLattice (q+1) g) :
    hypersurfaceResidue b i q g w = hypersurfaceResidue b' i' q g w := by
  obtain ⟨η,hη⟩ := residueRepresentative_exists b i q g hG w hw
  exact (hypersurfaceResidue_of_representative b i q g hG w η hη).trans
    (hypersurfaceResidue_of_representative b' i' q g hG' w η hη).symm

def hypersurfaceLogResidue (b : Basis ι A Ω[A⁄K]) (i : ι) (q : ℕ) (g : A) :
    logNumeratorLattice (K := K) (q+1) g →ₗ[A] (⋀[hypersurfaceRing g]^q Ω[hypersurfaceRing g⁄K]) :=
  (hypersurfaceResidue b i q g).comp (logNumeratorLattice _ _).subtype

theorem hypersurfaceLogResidue_surjective (b : Basis ι A Ω[A⁄K]) (i : ι)
    (q : ℕ) (g : A) (hG : D K A g = b i) :
    Function.Surjective (hypersurfaceLogResidue b i q g) := by
  intro v
  obtain ⟨α,hα⟩ := exteriorPower.map_surjective (n := q) (hypersurface_mapBaseChange_surjective (K := K) g) v
  obtain ⟨η,hη⟩ := toHypersurfaceExterior_surjective b q g α
  let w := logNumeratorMap q g η
  have hw : w ∈ logNumeratorLattice (q+1) g := by
    apply (mem_logNumeratorLattice (q+1) g w).mpr
    refine ⟨0,?_⟩
    change ExteriorAlgebra.ι A (D K A g) * (ExteriorAlgebra.ι A (D K A g) * η.val) =
      g • (0 : ExteriorAlgebra A Ω[A⁄K])
    rw [← mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul,smul_zero]
  refine ⟨⟨w,hw⟩,?_⟩
  change hypersurfaceResidue b i q g w = v
  have hRep : logResidueRepresentative q g w η := ⟨0,by simp [w]⟩
  rw [hypersurfaceResidue_of_representative b i q g hG w η hRep]
  have hMap := LinearMap.congr_fun (toHypersurfaceExterior_map (K := K) q g) η
  rw [← hMap]
  exact (congrArg _ hη).trans hα

#print axioms residueRepresentative_exists
#print axioms hypersurfaceLogResidue_surjective

end
end Mumford.Cubic
