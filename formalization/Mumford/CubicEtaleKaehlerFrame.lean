import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Kähler bases and their exterior powers through the étale polynomial
charts used in the Newton modification. -/

namespace Mumford.Cubic

open Module KaehlerDifferential TensorProduct

noncomputable section

variable {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A]
variable [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
variable [Algebra.FormallyEtale (MvPolynomial σ K) A]

def etalePolynomialKaehlerBasis : Basis σ A Ω[A⁄K] :=
  ((KaehlerDifferential.mvPolynomialBasis K σ).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial σ K) A)

theorem etalePolynomialKaehlerBasis_apply (i : σ) :
    etalePolynomialKaehlerBasis (K := K) (A := A) i =
      D K A (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)) := by
  rw [etalePolynomialKaehlerBasis,Basis.map_apply,Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,← LinearEquiv.apply_symm_apply
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial σ K) A)
      (D K A (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i))),
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

variable [LinearOrder σ]

def etalePolynomialLogScale (E : Finset σ)
    (hE : ∀ i ∈ E, IsUnit (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)))
    (i : σ) : Aˣ :=
  if h : i ∈ E then (hE i h).unit⁻¹ else 1

def etalePolynomialMixedWedgeBasis (E : Finset σ)
    (hE : ∀ i ∈ E, IsUnit (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)))
    (q : ℕ) : Basis (Set.powersetCard σ q) A (⋀[A]^q Ω[A⁄K]) :=
  ((etalePolynomialKaehlerBasis (K := K) (A := A)).unitsSMul
    (etalePolynomialLogScale E hE)).exteriorPower q

theorem etalePolynomialMixedWedgeBasis_apply (E : Finset σ)
    (hE : ∀ i ∈ E, IsUnit (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)))
    (q : ℕ) (s : Set.powersetCard σ q) :
    etalePolynomialMixedWedgeBasis E hE q s =
      exteriorPower.ιMulti_family A q (fun i =>
        (etalePolynomialLogScale E hE i : A) •
          D K A (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i))) s := by
  rw [etalePolynomialMixedWedgeBasis,exteriorPower.basis_apply]
  congr 2
  funext i
  rw [Basis.unitsSMul_apply,etalePolynomialKaehlerBasis_apply]
  rfl

def etalePolynomialBoundaryProduct (E : Finset σ) : A :=
  ∏ i ∈ E, algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)

theorem etalePolynomialBoundary_isUnit (E : Finset σ) {i : σ} (hi : i ∈ E) :
    IsUnit (algebraMap (MvPolynomial σ K)
      (Localization.Away (etalePolynomialBoundaryProduct (K := K) (A := A) E))
      (MvPolynomial.X i)) := by
  let t := etalePolynomialBoundaryProduct (K := K) (A := A) E
  change IsUnit (algebraMap A (Localization.Away t)
    (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i)))
  obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem (algebraMap (MvPolynomial σ K) A ∘ MvPolynomial.X) hi
  refine isUnit_of_dvd_unit ⟨algebraMap A (Localization.Away t) u,?_⟩
    (IsLocalization.Away.algebraMap_isUnit t)
  change t = algebraMap (MvPolynomial σ K) A (MvPolynomial.X i) * u at hu
  rw [← map_mul,← hu]

/-- The genuine exterior-power basis on an étale polynomial chart
after inverting the boundary equation. The basis contains (d x_i /
x_i) for the selected divisors and (d x_i) for the other coordinates. -/
def etalePolynomialLocalLogBasis (E : Finset σ) (q : ℕ) :
    let T := Localization.Away (etalePolynomialBoundaryProduct (K := K) (A := A) E)
    Basis (Set.powersetCard σ q) T (⋀[T]^q Ω[T⁄K]) :=
  etalePolynomialMixedWedgeBasis E (fun _ hi => etalePolynomialBoundary_isUnit (K := K) (A := A) E hi) q

section Lattice

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Fintype ι]

/-- Regularity in a given localized frame means that each frame
coefficient comes from the original ring. -/
theorem mem_frameLattice_iff (b : Basis ι S M) (x : M) :
    x ∈ Submodule.span R (Set.range b) ↔
      ∀ i, b.repr x i ∈ Set.range (algebraMap R S) := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j,rfl⟩ i
      classical
      by_cases h : j = i
      · subst j
        exact ⟨1,by simp⟩
      · exact ⟨0,by simp [h]⟩
    · intro i
      exact ⟨0,by simp⟩
    · intro y z _ _ hy hz i
      obtain ⟨a,ha⟩ := hy i
      obtain ⟨c,hc⟩ := hz i
      exact ⟨a+c, by simp [ha,hc]⟩
    · intro a y _ hy i
      obtain ⟨c,hc⟩ := hy i
      exact ⟨a*c, by rw [map_mul,hc,← algebraMap_smul S a y,map_smul]; rfl⟩
  · intro hx
    classical
    choose f hf using hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    rw [← hf,algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

end Lattice

#print axioms etalePolynomialKaehlerBasis_apply
#print axioms etalePolynomialMixedWedgeBasis_apply
#print axioms etalePolynomialLocalLogBasis
#print axioms mem_frameLattice_iff

end
end Mumford.Cubic
