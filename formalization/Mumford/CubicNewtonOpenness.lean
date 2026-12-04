import Mumford.CubicWeightedInitial

/-!
# The principal open for the two compact Newton boundaries

Over the coordinate ring of a parameter chart, the six edge and six
triangle determinants commute with specialization. Their product, together
with the coefficients of the Newton vertices, is nonzero at the checked
witness. On its principal open the compact initial forms of both normalized
equations are nondegenerate. The coefficient family is an explicit input.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

local notation "initial" => MvPolynomial.weightedHomogeneousComponent

section Resultants

variable {R S : Type*} [CommRing R] [CommRing S]

def edgeFaceResultant (δ : R) (f : R[X]) : R :=
  (criticalValueResultant f).eval (-δ)

def triangleFaceResultant (δ : R) (f g : R[X]) : R :=
  resultant (criticalValueResultant f) ((criticalValueResultant g).comp (reflectValue δ)) 3 3

theorem edgeFaceResultant_map (i : R →+* S) (δ : R) (f : R[X]) :
    i (edgeFaceResultant δ f) = edgeFaceResultant (i δ) (f.map i) := by
  rw [edgeFaceResultant, ← eval_map_apply, criticalValueResultant_map, map_neg, edgeFaceResultant]

theorem triangleFaceResultant_map (i : R →+* S) (δ : R) (f g : R[X]) :
    i (triangleFaceResultant δ f g) = triangleFaceResultant (i δ) (f.map i) (g.map i) := by
  rw [triangleFaceResultant, ← resultant_map_map, criticalValueResultant_map, Polynomial.map_comp,
    criticalValueResultant_map, show (reflectValue δ).map i = reflectValue (i δ) by simp [reflectValue],
    triangleFaceResultant]

end Resultants

instance : Fintype NewtonAxisPair := by
  classical
  exact ⟨{.pq, .pr, .qr}, by intro a; cases a <;> simp⟩

/-- Regular coefficients of the two normalized local equations over an affine parameter chart.
The index `0` is the chart at `o₀` and `1` is the chart at `o₁`. -/
structure NewtonFaceFamily (R : Type*) [CommRing R] where
  cubic : Fin 2 → R
  constant : Fin 2 → R
  quartic : Fin 2 → NewtonAxis → R[X]
  degree_le : ∀ j a, (quartic j a).natDegree ≤ 4
  constant_zero : ∀ j a, (quartic j a).coeff 0 = 0

namespace NewtonFaceFamily

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K]

def map (F : NewtonFaceFamily R) (i : R →+* S) : NewtonFaceFamily S where
  cubic j := i (F.cubic j)
  constant j := i (F.constant j)
  quartic j a := (F.quartic j a).map i
  degree_le j a := natDegree_map_le.trans (F.degree_le j a)
  constant_zero j a := by simp [coeff_map, F.constant_zero j a]

def chartCertificate (F : NewtonFaceFamily R) (j : Fin 2) : R :=
  (F.cubic j * F.constant j) *
    ((∏ a, (F.quartic j a).coeff 4) *
      ((∏ a, edgeFaceResultant (F.constant j) (F.quartic j a)) *
        ∏ a : NewtonAxisPair,
          triangleFaceResultant (F.constant j) (F.quartic j a.first) (F.quartic j a.second)))

def certificate (F : NewtonFaceFamily R) : R := ∏ j, F.chartCertificate j

theorem map_certificate (F : NewtonFaceFamily R) (i : R →+* S) :
    i F.certificate = (F.map i).certificate := by
  simp only [certificate, chartCertificate, map_prod, map_mul, edgeFaceResultant_map,
    triangleFaceResultant_map, map, coeff_map]

private theorem chartCertificate_ne_zero_iff (F : NewtonFaceFamily K) (j : Fin 2) :
    F.chartCertificate j ≠ 0 ↔
      (F.cubic j ≠ 0 ∧ F.constant j ≠ 0) ∧ (∀ a, (F.quartic j a).coeff 4 ≠ 0) ∧
      (∀ a, edgeFaceResultant (F.constant j) (F.quartic j a) ≠ 0) ∧
      (∀ a : NewtonAxisPair,
        triangleFaceResultant (F.constant j) (F.quartic j a.first) (F.quartic j a.second) ≠ 0) := by
  simp only [chartCertificate, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]

theorem quarticFaceTests_of_certificate_ne_zero [CharZero K] (F : NewtonFaceFamily K)
    (h : F.certificate ≠ 0) (j : Fin 2) :
    F.cubic j ≠ 0 ∧ QuarticFaceTests (F.constant j) (F.quartic j) := by
  have hchart : F.chartCertificate j ≠ 0 :=
    Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
  obtain ⟨⟨hκ, hδ⟩, hcoeff, hedge, htriangle⟩ := (chartCertificate_ne_zero_iff F j).mp hchart
  have hdeg (a : NewtonAxis) : (F.quartic j a).natDegree = 4 :=
    le_antisymm (F.degree_le j a) (le_natDegree_of_ne_zero (hcoeff a))
  refine ⟨hκ, ⟨hδ, hdeg, F.constant_zero j, ?_, ?_⟩⟩
  · intro a u hu hz
    have hv : (F.quartic j a).eval u = -F.constant j := by linear_combination hz
    have he := criticalValueResultant_eval_eq_zero_of_derivative (F.degree_le j a) hu
    exact hedge a (by simpa only [edgeFaceResultant, ← hv] using he)
  · intro a u v hu hv hz
    let f := F.quartic j a.first
    let g := F.quartic j a.second
    let δ := F.constant j
    have hfu := criticalValueResultant_eval_eq_zero_of_derivative (F.degree_le j a.first) hu
    have hgv := criticalValueResultant_eval_eq_zero_of_derivative (F.degree_le j a.second) hv
    have hval : -δ - f.eval u = g.eval v := by
      dsimp only [δ, f, g]
      linear_combination -hz
    have hsecond : ((criticalValueResultant g).comp (reflectValue δ)).eval (f.eval u) = 0 := by
      rw [eval_comp, reflectValue_eval, hval]
      exact hgv
    have h4 : (4 : K) ≠ 0 := by norm_num
    have hdegf := derivative_natDegree_of_quartic (hdeg a.first) h4
    have hdegg := derivative_natDegree_of_quartic (hdeg a.second) h4
    exact htriangle a (resultant_eq_zero_of_eval_eq_zero
      (criticalValueResultant_natDegree (F.degree_le j a.first) hdegf).le
      (reflectedCriticalValueResultant_natDegree (F.degree_le j a.second) hdegg δ).le
      (by decide) hfu hsecond)

def principalOpen (F : NewtonFaceFamily R) : TopologicalSpace.Opens (PrimeSpectrum R) :=
  PrimeSpectrum.basicOpen F.certificate

def fieldPoint (i : R →+* K) : PrimeSpectrum R := ⟨RingHom.ker i, RingHom.ker_isPrime i⟩

theorem fieldPoint_mem_principalOpen (F : NewtonFaceFamily R) (i : R →+* K) :
    fieldPoint i ∈ F.principalOpen ↔ (F.map i).certificate ≠ 0 := by
  simp [principalOpen, PrimeSpectrum.mem_basicOpen, fieldPoint, map_certificate]

theorem initial_has_nonzero_partial_of_mem_principalOpen [CharZero K]
    (F : NewtonFaceFamily R) (i : R →+* K) (hi : fieldPoint i ∈ F.principalOpen)
    (j : Fin 2) {w : NewtonVariable → ℝ} {m : ℝ} (hw : NewtonSupportingWeight w m)
    (g : MvPolynomial NewtonVariable K) (hg : ∀ n ∈ g.support, n .z = 0 ∧ 5 ≤ ∑ l, n l)
    (x : NewtonVariable → K) (hx : ∀ l, x l ≠ 0) :
    ∃ l, MvPolynomial.eval x (MvPolynomial.pderiv l
      (initial w m (normalizedLocalPolynomial (i (F.cubic j)) (i (F.constant j))
        (fun a => (F.quartic j a).map i) + g))) ≠ 0 := by
  have h := quarticFaceTests_of_certificate_ne_zero (F.map i) ((F.fieldPoint_mem_principalOpen i).mp hi) j
  rw [initial_normalizedLocalPolynomial_add_high_degree hw _ _ _ g hg]
  exact compactInitialFace_has_nonzero_partial h.1 h.2 hw x hx

end NewtonFaceFamily

section Witness

open NewtonCoefficientRing NewtonFaceFamily

variable (K : Type*) [Field K] [CharZero K]

/-- The normalized coefficients at the ordered eight-point witness and `λ = 8`. -/
def checkedFaceCoefficients : NewtonFaceFamily K where
  cubic j := if j = 0 then -1 / 6 else 4 / 3
  constant j := if j = 0 then delta0 K else delta1 K
  quartic j a := if j = 0 then edge0 K a else edge1 K a
  degree_le j a := by split <;> simp [edge0_natDegree, edge1_natDegree]
  constant_zero j a := by split <;> simp [edge0_coeff_zero, edge1_coeff_zero]

omit [CharZero K] in
private theorem injective_lift_ne_zero {R F : Type*} [CommRing R] [Field F]
    (i : R →+* K) (hi : Function.Injective i) (ρ : R →+* F) {r : R}
    (h : ρ r ≠ 0) : i r ≠ 0 := by
  intro hzero
  rw [hi (hzero.trans (map_zero i).symm), map_zero] at h
  exact h rfl

private theorem residue_triangle_ne_zero {F : Type*} [Field F] {δ : F} {f g : F[X]}
    (hf : f.natDegree ≤ 4) (hg : g.natDegree ≤ 4)
    (hdf : f.derivative.natDegree = 3) (hdg : g.derivative.natDegree = 3)
    (h : IsCoprime (criticalValueResultant f) ((criticalValueResultant g).comp (reflectValue δ))) :
    triangleFaceResultant δ f g ≠ 0 := by
  have hres := resultant_ne_zero _ _ h
  rw [criticalValueResultant_natDegree hf hdf, reflectedCriticalValueResultant_natDegree hg hdg δ] at hres
  exact hres

omit [CharZero K] in
private theorem quartic_coeff_ne_zero {f : K[X]} (h : f.natDegree = 4) : f.coeff 4 ≠ 0 := by
  rw [← h, coeff_natDegree, ne_eq, leadingCoeff_eq_zero]
  rintro rfl
  simp at h

theorem checkedFaceCoefficients_certificate_ne_zero : (checkedFaceCoefficients K).certificate ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply (chartCertificate_ne_zero_iff _ _).mpr
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · simp only [checkedFaceCoefficients, ite_true]
    refine ⟨⟨by norm_num, delta0_ne_zero⟩, fun a => quartic_coeff_ne_zero K (edge0_natDegree K a),
      fun a => ?_, fun a => ?_⟩
    · have h := injective_lift_ne_zero K (toCharZero K) (toCharZero_injective K) reduce19
        (r := edgeFaceResultant localizedDelta0 (localizedEdge0 a))
      simp only [edgeFaceResultant_map, localizedDelta0_reduce19, localizedEdge0_reduce19,
        localizedDelta0_toCharZero, localizedEdge0_toCharZero] at h
      exact h (criticalValueResultant_mod19_nonzero a)
    · have h := injective_lift_ne_zero K (toCharZero K) (toCharZero_injective K) reduce19
        (r := triangleFaceResultant localizedDelta0 (localizedEdge0 a.first) (localizedEdge0 a.second))
      simp only [triangleFaceResultant_map, localizedDelta0_reduce19, localizedEdge0_reduce19,
        localizedDelta0_toCharZero, localizedEdge0_toCharZero] at h
      exact h (residue_triangle_ne_zero (δ := 17)
        (edgeMod19_natDegree a.first).le (edgeMod19_natDegree a.second).le
        (edgeMod19_derivative_natDegree a.first) (edgeMod19_derivative_natDegree a.second)
        (criticalValueResultant_mod19_coprime a))
  · simp only [checkedFaceCoefficients, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    refine ⟨⟨by norm_num, delta1_ne_zero⟩, fun a => quartic_coeff_ne_zero K (edge1_natDegree K a),
      fun a => ?_, fun a => ?_⟩
    · have h := injective_lift_ne_zero K (toCharZero K) (toCharZero_injective K) reduce13
        (r := edgeFaceResultant localizedDelta1 (localizedEdge1 a))
      simp only [edgeFaceResultant_map, localizedDelta1_reduce13, localizedEdge1_reduce13,
        localizedDelta1_toCharZero, localizedEdge1_toCharZero] at h
      exact h (criticalValueResultant_mod13_nonzero a)
    · have h := injective_lift_ne_zero K (toCharZero K) (toCharZero_injective K) reduce13
        (r := triangleFaceResultant localizedDelta1 (localizedEdge1 a.first) (localizedEdge1 a.second))
      simp only [triangleFaceResultant_map, localizedDelta1_reduce13, localizedEdge1_reduce13,
        localizedDelta1_toCharZero, localizedEdge1_toCharZero] at h
      exact h (residue_triangle_ne_zero (δ := 6)
        (edgeMod13_natDegree a.first).le (edgeMod13_natDegree a.second).le
        (edgeMod13_derivative_natDegree a.first) (edgeMod13_derivative_natDegree a.second)
        (criticalValueResultant_mod13_coprime a))

theorem checkedSpecialization_mem_principalOpen {R : Type*} [CommRing R]
    (F : NewtonFaceFamily R) (i : R →+* K) (hi : F.map i = checkedFaceCoefficients K) :
    fieldPoint i ∈ F.principalOpen := by
  rw [F.fieldPoint_mem_principalOpen i, hi]
  exact checkedFaceCoefficients_certificate_ne_zero K

theorem principalOpen_nonempty_of_checked_specialization {R : Type*} [CommRing R]
    (F : NewtonFaceFamily R) (i : R →+* K) (hi : F.map i = checkedFaceCoefficients K) :
    (F.principalOpen : Set (PrimeSpectrum R)).Nonempty :=
  ⟨fieldPoint i, checkedSpecialization_mem_principalOpen K F i hi⟩

end Witness

end

end Mumford.Cubic
