import Mumford.CubicNativeCrossingComplex

/-! Residue is a morphism to the shifted logarithmic de Rham complex
of the strict transform; the sign is the normal exterior sign. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization

noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {A ι κ : Type} [CommRing A] [Algebra ℂ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

theorem hypersurfaceResidue_nativeLogDifferential
    (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (q : ℕ) (g : A) (hNormal : D ℂ A g = b i)
    (hg : IsRegular g) (w : logNumeratorLattice (K := ℂ) (q+1) g) :
    hypersurfaceResidue b i (q+1) g (nativeLogDifferential b (q+1) g hg w).val =
      -nativeExteriorDerivative (hypersurfaceRing g) q (hypersurfaceResidue b i q g w.val) := by
  obtain ⟨η,hη⟩ := residueRepresentative_exists b i q g hNormal w.val w.property
  have hRep : logResidueRepresentative (q+1) g (nativeLogDifferential b (q+1) g hg w).val
      (-nativeExteriorDerivative A q η) := by
    obtain ⟨z,hz⟩ := hη
    have hQ : logNumeratorQuotient b (q+1) g hg w = logNumeratorMap (q+1) g z := by
      apply exterior_smul_injective b (q+2) hg
      change g • logNumeratorQuotient b (q+1) g hg w = g • logNumeratorMap (q+1) g z
      rw [logNumeratorQuotient_spec,hz,map_add,logNumeratorMap_squared,map_smul,zero_add]
    refine ⟨nativeExteriorDerivative A (q+1) z,?_⟩
    change nativeExteriorDerivative A (q+1) w.val - logNumeratorQuotient b (q+1) g hg w =
      logNumeratorMap (q+1) g (-nativeExteriorDerivative A q η) + g • nativeExteriorDerivative A (q+1) z
    rw [hQ,hz,map_add,nativeExteriorDerivative_smul,nativeExteriorDerivative_logNumeratorMap,map_neg]
    abel
  rw [hypersurfaceResidue_of_representative b i (q+1) g hNormal _ _ hRep,
    hypersurfaceResidue_of_representative b i q g hNormal w.val η hη,
    nativeExteriorDerivative_natural_coefficient,map_neg]

theorem hypersurfaceResidue_boundaryQuotient
    (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (q : ℕ) (g t : A)
    (b' : Basis κ (hypersurfaceRing g) Ω[hypersurfaceRing g⁄ℂ])
    (hNormal : D ℂ A g = b i) (ht : IsRegular t)
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (w : logNumeratorLattice (K := ℂ) (q+1) t) (hw : w.val ∈ logNumeratorLattice (q+1) g) :
    hypersurfaceResidue b i (q+1) g (logNumeratorQuotient b (q+1) t ht w) =
      -logNumeratorQuotient b' q (algebraMap A (hypersurfaceRing g) t) ht'
        ⟨hypersurfaceResidue b i q g w.val,hypersurfaceResidue_mem_reducedBoundary b i q g t hNormal w.val hw w.property⟩ := by
  let B := hypersurfaceRing g
  obtain ⟨η,hη⟩ := residueRepresentative_exists b i q g hNormal w.val hw
  let u := logNumeratorQuotient b (q+1) t ht w
  have hU : t • u = logNumeratorMap (q+1) t w.val := logNumeratorQuotient_spec b (q+1) t ht w
  have hRep : logResidueRepresentative (q+1) g (t • u) (-logNumeratorMap q t η) := by
    obtain ⟨z,hz⟩ := hη
    refine ⟨logNumeratorMap (q+1) t z,?_⟩
    rw [hU,hz,map_add,map_smul,map_neg,logNumeratorMap_anticomm]
  let t' := algebraMap A B t
  apply exterior_smul_injective b' (q+1) ht'
  change t' • hypersurfaceResidue b i (q+1) g u = t' • (-logNumeratorQuotient b' q t' ht' _)
  rw [smul_neg,logNumeratorQuotient_spec]
  change t' • hypersurfaceResidue b i (q+1) g u =
    -logNumeratorMap q t' (hypersurfaceResidue b i q g w.val)
  rw [algebraMap_smul B, ← map_smul,
    hypersurfaceResidue_of_representative b i (q+1) g hNormal _ _ hRep,
    hypersurfaceResidue_of_representative b i q g hNormal w.val η hη,map_neg]
  exact congrArg Neg.neg (LinearMap.congr_fun
    (coefficientExteriorMap_logNumeratorMap (K := ℂ) (B := B) q t) η)

theorem logNumeratorQuotient_crossing (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A)
    (hg : IsRegular g) (ht : IsRegular t)
    (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (w : logNumeratorLattice (K := ℂ) q (g*t)) :
    logNumeratorQuotient b q (g*t) (hg.mul ht) w =
      logNumeratorQuotient b q g hg ⟨w.val,(mem_logNumeratorLattice_mul b q g t ht' hg' w.val w.property).1⟩ +
      logNumeratorQuotient b q t ht ⟨w.val,(mem_logNumeratorLattice_mul b q g t ht' hg' w.val w.property).2⟩ := by
  have hw := mem_logNumeratorLattice_mul b q g t ht' hg' w.val w.property
  let wG : logNumeratorLattice (K := ℂ) q g := ⟨w.val,hw.1⟩
  let wT : logNumeratorLattice (K := ℂ) q t := ⟨w.val,hw.2⟩
  apply exterior_smul_injective b (q+1) (hg.mul ht)
  change (g*t) • logNumeratorQuotient b q (g*t) (hg.mul ht) w =
    (g*t) • (logNumeratorQuotient b q g hg wG + logNumeratorQuotient b q t ht wT)
  rw [logNumeratorQuotient_spec, logNumeratorMap_mul, smul_add]
  change g • logNumeratorMap q t wT.val + t • logNumeratorMap q g wG.val = _
  rw [← logNumeratorQuotient_spec b q t ht wT,← logNumeratorQuotient_spec b q g hg wG,
    smul_smul,smul_smul,mul_comm t g]
  exact add_comm _ _

theorem crossingRegularNumerator_differential (b : Basis ι A Ω[A⁄ℂ]) (q : ℕ) (g t : A)
    (hg : IsRegular g) (ht : IsRegular t)
    (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (w : logNumeratorLattice (K := ℂ) (q+1) t) :
    nativeLogDifferential b (q+1) (g*t) (hg.mul ht) (crossingRegularNumerator b q g t ht' hg' w) =
      crossingRegularNumerator b (q+1) g t ht' hg' (nativeLogDifferential b (q+1) t ht w) := by
  let v := crossingRegularNumerator b q g t ht' hg' w
  have hv := mem_logNumeratorLattice_mul b (q+1) g t ht' hg' v.val v.property
  let vG : logNumeratorLattice (K := ℂ) (q+1) g := ⟨v.val,hv.1⟩
  let vT : logNumeratorLattice (K := ℂ) (q+1) t := ⟨v.val,hv.2⟩
  have hG : logNumeratorQuotient b (q+1) g hg vG = logNumeratorMap (q+1) g w.val := by
    apply exterior_smul_injective b (q+2) hg
    change g • logNumeratorQuotient b (q+1) g hg vG = g • logNumeratorMap (q+1) g w.val
    rw [logNumeratorQuotient_spec]
    exact map_smul (logNumeratorMap (q+1) g) g w.val
  have hT : vT = g • w := rfl
  apply Subtype.ext
  change nativeExteriorDerivative A (q+1) (g • w.val) - logNumeratorQuotient b (q+1) (g*t) (hg.mul ht) v =
    g • (nativeExteriorDerivative A (q+1) w.val - logNumeratorQuotient b (q+1) t ht w)
  rw [logNumeratorQuotient_crossing b (q+1) g t hg ht hg' ht' v]
  change nativeExteriorDerivative A (q+1) (g • w.val) -
      (logNumeratorQuotient b (q+1) g hg vG + logNumeratorQuotient b (q+1) t ht vT) = _
  rw [hG,hT,nativeExteriorDerivative_smul,map_smul (logNumeratorQuotient b (q+1) t ht) g w,smul_sub]
  abel

theorem crossingLogResidue_differential (b : Basis ι A Ω[A⁄ℂ]) (i : ι) (q : ℕ) (g t : A)
    (b' : Basis κ (hypersurfaceRing g) Ω[hypersurfaceRing g⁄ℂ])
    (hNormal : D ℂ A g = b i) (hg : IsRegular g) (ht : IsRegular t)
    (hg' : IsRegular (algebraMap A (hypersurfaceRing t) g))
    (ht' : IsRegular (algebraMap A (hypersurfaceRing g) t))
    (w : logNumeratorLattice (K := ℂ) (q+1) (g*t)) :
    crossingLogResidue b i (q+1) g t hNormal ht' hg' (nativeLogDifferential b (q+1) (g*t) (hg.mul ht) w) =
      -nativeLogDifferential b' q (algebraMap A (hypersurfaceRing g) t) ht'
        (crossingLogResidue b i q g t hNormal ht' hg' w) := by
  let B := hypersurfaceRing g
  let t' := algebraMap A B t
  have hw := mem_logNumeratorLattice_mul b (q+1) g t ht' hg' w.val w.property
  let wG : logNumeratorLattice (K := ℂ) (q+1) g := ⟨w.val,hw.1⟩
  let wT : logNumeratorLattice (K := ℂ) (q+1) t := ⟨w.val,hw.2⟩
  let v := crossingLogResidue b i q g t hNormal ht' hg' w
  apply Subtype.ext
  change hypersurfaceResidue b i (q+1) g (nativeExteriorDerivative A (q+1) w.val -
      logNumeratorQuotient b (q+1) (g*t) (hg.mul ht) w) =
    -(nativeExteriorDerivative B q v.val - logNumeratorQuotient b' q t' ht' v)
  rw [logNumeratorQuotient_crossing b (q+1) g t hg ht hg' ht' w, ← sub_sub, map_sub]
  change hypersurfaceResidue b i (q+1) g (nativeLogDifferential b (q+1) g hg wG).val -
      hypersurfaceResidue b i (q+1) g (logNumeratorQuotient b (q+1) t ht wT) =
    -(nativeExteriorDerivative B q v.val - logNumeratorQuotient b' q t' ht' v)
  rw [hypersurfaceResidue_nativeLogDifferential b i q g hNormal hg wG,
    hypersurfaceResidue_boundaryQuotient b i q g t b' hNormal ht ht' wT hw.1]
  change -nativeExteriorDerivative B q v.val - (-logNumeratorQuotient b' q t' ht' v) = _
  abel

#print axioms hypersurfaceResidue_nativeLogDifferential
#print axioms crossingRegularNumerator_differential
#print axioms crossingLogResidue_differential

end
end Mumford.Cubic
