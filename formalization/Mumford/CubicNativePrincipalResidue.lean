import Mumford.CubicNativePrincipalConormal
import Mumford.CubicNativeNormalWedge
import Mumford.CubicLogNumeratorBaseChange

/-! The coefficient of the normal logarithmic differential is an
actual exterior Kähler form of the principal hypersurface. -/

namespace Mumford.Cubic

open KaehlerDifferential Module TensorProduct
open scoped TensorProduct
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

abbrev normalTensor (K : Type*) {A : Type*} [CommRing K] [CommRing A] [Algebra K A] (g : A) :=
  (hypersurfaceRing g) ⊗[A] Ω[A⁄K]

def toHypersurfaceExterior (q : ℕ) (g : A) :
    (⋀[A]^q Ω[A⁄K]) →ₗ[A] (⋀[hypersurfaceRing g]^q (normalTensor K g)) :=
  BaseChange.map (TensorProduct.mk A (hypersurfaceRing g) Ω[A⁄K] 1) q

theorem toHypersurfaceExterior_map (q : ℕ) (g : A) :
    ((exteriorPower.map q (KaehlerDifferential.mapBaseChange K A (hypersurfaceRing g))).restrictScalars A).comp
        (toHypersurfaceExterior (K := K) q g) =
      coefficientExteriorMap K A (hypersurfaceRing g) q := by
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span A q Ω[A⁄K])]
  rintro ⟨_,⟨v,rfl⟩⟩
  simp only [LinearMap.comp_apply,LinearMap.restrictScalars_apply,toHypersurfaceExterior,BaseChange.map_mk,
    exteriorPower.map_apply_ιMulti,Function.comp_apply,TensorProduct.mk_apply,
    KaehlerDifferential.mapBaseChange_tmul,one_smul,coefficientExteriorMap_mk]
  congr 1
  funext i
  simp [KaehlerDifferential.mapBaseChange_tmul]

theorem toHypersurfaceExterior_logNumeratorMap_val (q : ℕ) (g : A)
    (v : ⋀[A]^q Ω[A⁄K]) :
    (toHypersurfaceExterior (K := K) (q+1) g (logNumeratorMap q g v)).val =
      ExteriorAlgebra.ι (hypersurfaceRing g) (1 ⊗ₜ[A] D K A g) *
        (toHypersurfaceExterior (K := K) q g v).val := by
  let B := hypersurfaceRing g
  let L := (((⋀[B]^(q+1) (normalTensor K g)).subtype.restrictScalars A).comp
    (toHypersurfaceExterior (K := K) (q+1) g)).comp (logNumeratorMap q g)
  let R := ((LinearMap.mulLeft B (ExteriorAlgebra.ι B (1 ⊗ₜ[A] D K A g))).restrictScalars A).comp
    (((⋀[B]^q (normalTensor K g)).subtype.restrictScalars A).comp (toHypersurfaceExterior q g))
  change L v = R v
  have h : L = R := by
    rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ (exteriorPower.ιMulti_span A q Ω[A⁄K])]
    rintro ⟨_,⟨w,rfl⟩⟩
    simp only [L,R,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
      logNumeratorMap_ιMulti,toHypersurfaceExterior,BaseChange.map_mk,TensorProduct.mk_apply,
      Submodule.coe_subtype,exteriorPower.ιMulti_apply_coe]
    change ExteriorAlgebra.ιMulti B (q+1)
        (fun j => (1 : B) ⊗ₜ[A] (Fin.cons (D K A g) w j)) =
      ExteriorAlgebra.ι B ((1 : B) ⊗ₜ[A] D K A g) *
        ExteriorAlgebra.ιMulti B q (fun j => (1 : B) ⊗ₜ[A] w j)
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    have hTail :
        (fun j => (1 : B) ⊗ₜ[A] (Fin.cons (D K A g) w j)) ∘ Fin.succ =
          (fun j => (1 : B) ⊗ₜ[A] w j) := by
      funext i
      rw [Function.comp_apply,Fin.cons_succ]
    rw [Matrix.vecTail,hTail]
    rfl
  exact LinearMap.congr_fun h v

def hypersurfaceResidue {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Basis ι A Ω[A⁄K])
    (i : ι) (q : ℕ) (g : A) :
    (⋀[A]^(q+1) Ω[A⁄K]) →ₗ[A] (⋀[hypersurfaceRing g]^q Ω[hypersurfaceRing g⁄K]) :=
  ((exteriorPower.map q (KaehlerDifferential.mapBaseChange K A (hypersurfaceRing g))).restrictScalars A).comp
    (((normalContractionDegree (b.baseChange (hypersurfaceRing g)) i q).restrictScalars A).comp
      (toHypersurfaceExterior (q+1) g))

theorem hypersurfaceResidue_of_representative {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄K]) (i : ι) (q : ℕ) (g : A) (hG : D K A g = b i)
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (η : ⋀[A]^q Ω[A⁄K])
    (h : logResidueRepresentative q g w η) :
    hypersurfaceResidue b i q g w = coefficientExteriorMap K A (hypersurfaceRing g) q η := by
  let B := hypersurfaceRing g
  let b' := b.baseChange B
  let f := KaehlerDifferential.mapBaseChange K A B
  let θ := toHypersurfaceExterior (K := K) q g η
  have hZero : (algebraMap A B) g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
  have hN : b' i = 1 ⊗ₜ[A] D K A g := by
    rw [hG,show b' i = _ from Basis.baseChange_apply B b i]
  have hFN : f (b' i) = 0 := by
    rw [hN,show f (1 ⊗ₜ[A] D K A g) = _ from KaehlerDifferential.mapBaseChange_tmul ..,
      KaehlerDifferential.map_D,hZero,map_zero,smul_zero]
  have hLift : (toHypersurfaceExterior (K := K) (q+1) g w).val =
      ExteriorAlgebra.ι B (b' i) * θ.val := by
    obtain ⟨z,rfl⟩ := h
    rw [map_add,map_smul,← algebraMap_smul B g (toHypersurfaceExterior (K := K) (q+1) g z),
      hZero,zero_smul,add_zero,toHypersurfaceExterior_logNumeratorMap_val, ← hN]
  have hContract :
      ExteriorAlgebra.map f (normalContraction b' i (ExteriorAlgebra.ι B (b' i) * θ.val)) =
        ExteriorAlgebra.map f θ.val := by
    have hh := congrArg (ExteriorAlgebra.map f) (normalContraction_homotopy b' i θ.val)
    simpa only [map_add,map_mul,ExteriorAlgebra.map_apply_ι,hFN,map_zero,zero_mul,zero_add] using hh
  have hMap := LinearMap.congr_fun (toHypersurfaceExterior_map (K := K) q g) η
  change exteriorPower.map q f θ = _ at hMap
  rw [← hMap]
  apply Subtype.ext
  simp only [hypersurfaceResidue,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
    exteriorPower.coe_map,normalContractionDegree]
  exact (congrArg (fun v => ExteriorAlgebra.map f (normalContraction b' i v)) hLift).trans hContract

theorem hypersurfaceResidue_representatives_agree {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄K]) (i : ι) (q : ℕ) (g : A) (hG : D K A g = b i)
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (η η' : ⋀[A]^q Ω[A⁄K])
    (h : logResidueRepresentative q g w η) (h' : logResidueRepresentative q g w η') :
    coefficientExteriorMap K A (hypersurfaceRing g) q η =
      coefficientExteriorMap K A (hypersurfaceRing g) q η' :=
  (hypersurfaceResidue_of_representative b i q g hG w η h).symm.trans
    (hypersurfaceResidue_of_representative b i q g hG w η' h')

#print axioms hypersurfaceResidue_of_representative
#print axioms hypersurfaceResidue_representatives_agree

end
end Mumford.Cubic
