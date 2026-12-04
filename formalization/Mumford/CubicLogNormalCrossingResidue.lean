import Mumford.CubicNativePrincipalResidueExact

/-! A residue along a smooth component in the presence of a second
divisor. All forms are the actual Kähler exterior powers, written as
numerators over the chosen local boundary equations. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {K A ι : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype ι] [LinearOrder ι]

theorem logNumeratorMap_mul (q : ℕ) (g t : A) (w : ⋀[A]^q Ω[A⁄K]) :
    logNumeratorMap q (g*t) w = g • logNumeratorMap q t w + t • logNumeratorMap q g w := by
  apply Subtype.ext
  change ExteriorAlgebra.ι A (D K A (g*t)) * w.val =
    g • (ExteriorAlgebra.ι A (D K A t) * w.val) +
    t • (ExteriorAlgebra.ι A (D K A g) * w.val)
  rw [Derivation.leibniz,map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc]

theorem logNumeratorMap_anticomm (q : ℕ) (g t : A) (w : ⋀[A]^q Ω[A⁄K]) :
    logNumeratorMap (q+1) g (logNumeratorMap q t w) =
      -logNumeratorMap (q+1) t (logNumeratorMap q g w) := by
  apply Subtype.ext
  change ExteriorAlgebra.ι A (D K A g) * (ExteriorAlgebra.ι A (D K A t) * w.val) =
    -(ExteriorAlgebra.ι A (D K A t) * (ExteriorAlgebra.ι A (D K A g) * w.val))
  rw [← mul_assoc, ← mul_assoc, ← neg_mul]
  exact congrArg (fun x => x * w.val) (eq_neg_of_add_eq_zero_left
    (ExteriorAlgebra.ι_add_mul_swap (R := A) (D K A g) (D K A t)))

private theorem exterior_cancel_mod_normal (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g t : A)
    (ht : IsRegular (algebraMap A (hypersurfaceRing g) t)) (w : ⋀[A]^q Ω[A⁄K]) :
    (∃ v : ⋀[A]^q Ω[A⁄K], t • w = g • v) → ∃ v : ⋀[A]^q Ω[A⁄K], w = g • v := by
  rintro ⟨v,hv⟩
  apply (toHypersurfaceExterior_eq_zero_iff b q g w).mp
  let f := toHypersurfaceExterior (K := K) q g
  have he : t • f w = 0 := by
    rw [← map_smul, hv, map_smul, ← algebraMap_smul (hypersurfaceRing g)]
    have hg : algebraMap A (hypersurfaceRing g) g = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton g))
    rw [hg,zero_smul]
  let c := (b.baseChange (hypersurfaceRing g)).exteriorPower q
  apply c.repr.injective
  ext j
  have hj := congrArg (fun x => c.repr x j) he
  rw [← algebraMap_smul (hypersurfaceRing g)] at hj
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_zero,Finsupp.zero_apply] at hj
  simp only [map_zero,Finsupp.zero_apply]
  exact ht.left (hj.trans (mul_zero _).symm)

private theorem mem_logNumeratorLattice_iff_map (q : ℕ) (g : A) (w : ⋀[A]^q Ω[A⁄K]) :
    w ∈ logNumeratorLattice q g ↔ ∃ v, logNumeratorMap q g w = g • v := by
  rw [mem_logNumeratorLattice]
  exact exists_congr fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem smul_mem_logNumeratorLattice_iff (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g t : A)
    (ht : IsRegular (algebraMap A (hypersurfaceRing g) t)) (w : ⋀[A]^q Ω[A⁄K]) :
    t • w ∈ logNumeratorLattice q g ↔ w ∈ logNumeratorLattice q g := by
  rw [mem_logNumeratorLattice_iff_map, mem_logNumeratorLattice_iff_map,map_smul]
  exact ⟨exterior_cancel_mod_normal b (q+1) g t ht _,fun ⟨v,h⟩ =>
    ⟨t • v,by rw [h,smul_comm]⟩⟩

theorem logNumeratorLattice_mul (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g t : A)
    (hT : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hG : IsRegular (algebraMap A (hypersurfaceRing t) g)) :
    logNumeratorLattice (K := K) q (g*t) = logNumeratorLattice q g ⊓ logNumeratorLattice q t := by
  ext w
  rw [Submodule.mem_inf,mem_logNumeratorLattice_iff_map,mem_logNumeratorLattice_iff_map,
    mem_logNumeratorLattice_iff_map,logNumeratorMap_mul]
  constructor
  · rintro ⟨v,hv⟩
    constructor
    · apply exterior_cancel_mod_normal b (q+1) g t hT
      refine ⟨t • v - logNumeratorMap q t w,?_⟩
      rw [smul_sub,smul_smul,← hv, add_sub_cancel_left]
    · apply exterior_cancel_mod_normal b (q+1) t g hG
      refine ⟨g • v - logNumeratorMap q g w,?_⟩
      rw [smul_sub,smul_smul,mul_comm t g,← hv,add_sub_cancel_right]
  · rintro ⟨⟨v,hv⟩,⟨u,hu⟩⟩
    refine ⟨u+v,?_⟩
    rw [hu,hv,smul_add,smul_smul,smul_smul,mul_comm t g]

theorem mem_logNumeratorLattice_mul (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g t : A)
    (hT : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hG : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (w : ⋀[A]^q Ω[A⁄K]) (h : w ∈ logNumeratorLattice q (g*t)) :
    w ∈ logNumeratorLattice q g ∧ w ∈ logNumeratorLattice q t :=
  Submodule.mem_inf.mp (logNumeratorLattice_mul b q g t hT hG ▸ h)

theorem logNumeratorMap_mem_crossing (q : ℕ) (g t : A) (w : ⋀[A]^q Ω[A⁄K])
    (hw : w ∈ logNumeratorLattice q g) :
    logNumeratorMap q t w ∈ logNumeratorLattice (q+1) g := by
  obtain ⟨v,hv⟩ := (mem_logNumeratorLattice_iff_map q g w).mp hw
  apply (mem_logNumeratorLattice_iff_map _ _ _).mpr
  refine ⟨-logNumeratorMap (q+1) t v,?_⟩
  rw [logNumeratorMap_anticomm,hv,map_smul,smul_neg]

theorem hypersurfaceResidue_mem_reducedBoundary (b : Basis ι A Ω[A⁄K]) (i : ι) (q : ℕ)
    (g t : A) (hg : D K A g = b i)
    (w : ⋀[A]^(q+1) Ω[A⁄K]) (wg : w ∈ logNumeratorLattice (q+1) g)
    (wt : w ∈ logNumeratorLattice (q+1) t) :
    hypersurfaceResidue b i q g w ∈ logNumeratorLattice q (algebraMap A (hypersurfaceRing g) t) := by
  let B := hypersurfaceRing g
  obtain ⟨η,hη⟩ := residueRepresentative_exists b i q g hg w wg
  obtain ⟨u,hu⟩ := (mem_logNumeratorLattice_iff_map _ _ w).mp wt
  have hRep : logResidueRepresentative (q+1) g (t • u) (-logNumeratorMap q t η) := by
    obtain ⟨z,hz⟩ := hη
    refine ⟨logNumeratorMap (q+1) t z,?_⟩
    rw [← hu,hz,map_add,map_smul,map_neg,logNumeratorMap_anticomm]
  have hRes := hypersurfaceResidue_of_representative b i (q+1) g hg _ _ hRep
  rw [map_smul,map_neg, ← algebraMap_smul B] at hRes
  have hNat := LinearMap.congr_fun (coefficientExteriorMap_logNumeratorMap
    (K := K) (A := A) (B := B) q t) η
  change coefficientExteriorMap K A B (q+1) (logNumeratorMap q t η) =
    logNumeratorMap q (algebraMap A B t) (coefficientExteriorMap K A B q η) at hNat
  rw [hNat] at hRes
  apply (mem_logNumeratorLattice_iff_map _ _ _).mpr
  refine ⟨-hypersurfaceResidue b i (q+1) g u,?_⟩
  rw [hypersurfaceResidue_of_representative b i q g hg w η hη, smul_neg,hRes,neg_neg]

def crossingRegularNumerator (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g t : A)
    (ht : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg : IsRegular (algebraMap A (hypersurfaceRing t) g)) :
    logNumeratorLattice (K := K) (q+1) t →ₗ[A] logNumeratorLattice (K := K) (q+1) (g*t) :=
  ((LinearMap.lsmul A (⋀[A]^(q+1) Ω[A⁄K]) g).comp
      (logNumeratorLattice (K := K) (q+1) t).subtype).codRestrict (logNumeratorLattice (K := K) (q+1) (g*t))
    (fun w => by
      change g • w.val ∈ logNumeratorLattice (q+1) (g*t)
      rw [logNumeratorLattice_mul b (q+1) g t ht hg,Submodule.mem_inf]
      refine ⟨?_,Submodule.smul_mem _ _ w.property⟩
      exact (mem_logNumeratorLattice_iff_map _ _ _).mpr ⟨_,map_smul _ _ _⟩)

def crossingLogResidue (b : Basis ι A Ω[A⁄K]) (i : ι) (q : ℕ) (g t : A)
    (hNormal : D K A g = b i)
    (ht : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg : IsRegular (algebraMap A (hypersurfaceRing t) g)) :
    logNumeratorLattice (K := K) (q+1) (g*t) →ₗ[A]
      logNumeratorLattice (K := K) q (algebraMap A (hypersurfaceRing g) t) :=
  ((hypersurfaceResidue b i q g).comp (logNumeratorLattice (q+1) (g*t)).subtype).codRestrict
    ((logNumeratorLattice q (algebraMap A (hypersurfaceRing g) t)).restrictScalars A) (fun w => by
      have hw := mem_logNumeratorLattice_mul b (q+1) g t ht hg w.val w.property
      exact hypersurfaceResidue_mem_reducedBoundary b i q g t hNormal w.val hw.1 hw.2)

theorem crossingLogResidue_exact (b : Basis ι A Ω[A⁄K]) (i : ι) (q : ℕ) (g t : A)
    (hNormal : D K A g = b i)
    (ht : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg : IsRegular (algebraMap A (hypersurfaceRing t) g)) :
    Function.Exact (crossingRegularNumerator b q g t ht hg) (crossingLogResidue b i q g t hNormal ht hg) := by
  intro w
  have hw := mem_logNumeratorLattice_mul b (q+1) g t ht hg w.val w.property
  constructor
  · intro hR
    let w' : logNumeratorLattice (K := K) (q+1) g := ⟨w.val,hw.1⟩
    have hR' : hypersurfaceLogResidue b i q g w' = 0 := congrArg Subtype.val hR
    obtain ⟨η,hη⟩ := (hypersurfaceLogResidue_exact b i q g hNormal w').mp hR'
    have hη' : g • η = w.val := congrArg Subtype.val hη
    have ηt : η ∈ logNumeratorLattice (q+1) t :=
      (smul_mem_logNumeratorLattice_iff b (q+1) t g hg η).mp (hη'.symm ▸ hw.2)
    exact ⟨⟨η,ηt⟩,Subtype.ext hη'⟩
  · rintro ⟨η,hη⟩
    apply Subtype.ext
    change hypersurfaceResidue b i q g w.val = 0
    have hVal : g • η.val = w.val := congrArg Subtype.val hη
    have hRep : logResidueRepresentative q g w.val 0 := ⟨η.val,by simpa only [map_zero,zero_add] using hVal.symm⟩
    rw [hypersurfaceResidue_of_representative b i q g hNormal _ _ hRep,map_zero]

theorem crossingRegularNumerator_injective (b : Basis ι A Ω[A⁄K]) (q : ℕ) (g t : A)
    (ht : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg : IsRegular (algebraMap A (hypersurfaceRing t) g)) (hReg : IsRegular g) :
    Function.Injective (crossingRegularNumerator b q g t ht hg) := by
  intro x y h
  apply Subtype.ext
  apply hypersurfaceRegularNumerator_injective b q g hReg
  have hEq : g • x.val = g • y.val := congrArg Subtype.val h
  exact Subtype.ext hEq

theorem crossingLogResidue_surjective_of_numeratorLift
    (b : Basis ι A Ω[A⁄K]) (i : ι) (q : ℕ) (g t : A)
    (hNormal : D K A g = b i)
    (ht : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (hg : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (hLift : Function.Surjective (logNumeratorRestriction (K := K) (B := hypersurfaceRing g) q t)) :
    Function.Surjective (crossingLogResidue b i q g t hNormal ht hg) := by
  intro v
  obtain ⟨η,hη⟩ := hLift v
  let w := logNumeratorMap q g η.val
  have hW : w ∈ logNumeratorLattice (q+1) (g*t) := by
    rw [logNumeratorLattice_mul b (q+1) g t ht hg,Submodule.mem_inf]
    refine ⟨?_,logNumeratorMap_mem_crossing q t g η.val η.property⟩
    apply (mem_logNumeratorLattice _ _ _).mpr
    refine ⟨0,?_⟩
    change ExteriorAlgebra.ι A (D K A g) * (ExteriorAlgebra.ι A (D K A g) * η.val) =
      g • (0 : ExteriorAlgebra A Ω[A⁄K])
    rw [← mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul,smul_zero]
  refine ⟨⟨w,hW⟩,Subtype.ext ?_⟩
  change hypersurfaceResidue b i q g w = v.val
  have hRep : logResidueRepresentative q g w η.val := ⟨0,by simp [w]⟩
  rw [hypersurfaceResidue_of_representative b i q g hNormal _ _ hRep]
  exact congrArg Subtype.val hη

#print axioms logNumeratorLattice_mul
#print axioms hypersurfaceResidue_mem_reducedBoundary
#print axioms crossingLogResidue_exact
#print axioms crossingRegularNumerator_injective
#print axioms crossingLogResidue_surjective_of_numeratorLift

end
end Mumford.Cubic
