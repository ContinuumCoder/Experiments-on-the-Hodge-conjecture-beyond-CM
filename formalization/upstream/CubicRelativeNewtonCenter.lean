import MumfordUpstream.CubicRelativeCenterComparison

/-! The monomial Newton center and the corrected center over an arbitrary coefficient ring. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

set_option maxHeartbeats 5600000
set_option maxRecDepth 10000

variable (R : Type*) [CommRing R]

abbrev RelativeNewtonCoordinates := MvPolynomial (Fin 5) R
abbrev relativeNewtonOriginIdeal : Ideal (RelativeNewtonCoordinates R) := idealOfVars (Fin 5) R

def relativeAmpleGenerator (g : AmpleGeneratorIndex) : RelativeNewtonCoordinates R :=
  monomial (Finsupp.equivFunOnFinite.symm fun j => (ampleGeneratorCharacter g j).toNat) 1

def relativeAmpleMonomialIdeal : Ideal (RelativeNewtonCoordinates R) :=
  Ideal.span (Set.range (relativeAmpleGenerator R))

theorem relativeAmpleMonomialIdeal_le_origin [Nontrivial R] :
    relativeAmpleMonomialIdeal R ≤ relativeNewtonOriginIdeal R := by
  apply Ideal.span_le.mpr
  rintro _ ⟨g,rfl⟩
  have hPos : ∀ g : AmpleGeneratorIndex, ∃ i : Fin 5, 0 < ampleGeneratorCharacter g i := by decide
  obtain ⟨i,hi⟩ := hPos g
  let d : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (ampleGeneratorCharacter g j).toNat)
  change monomial d 1 ∈ relativeNewtonOriginIdeal R
  rw [← pow_one (relativeNewtonOriginIdeal R)]
  apply (monomial_mem_pow_idealOfVars_iff 1 d one_ne_zero).mpr
  have hd := Finsupp.le_degree i d
  change (ampleGeneratorCharacter g i).toNat ≤ d.degree at hd
  omega

theorem relativeAmpleMonomialIdeal_map {S : Type*} [CommRing S] (e : R →+* S) :
    (relativeAmpleMonomialIdeal R).map (MvPolynomial.map e) = relativeAmpleMonomialIdeal S := by
  unfold relativeAmpleMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,by simp [relativeAmpleGenerator]⟩
  · rintro ⟨g,rfl⟩
    exact ⟨relativeAmpleGenerator R g,⟨g,rfl⟩,by simp [relativeAmpleGenerator]⟩

private theorem relativeAmpleAxisPower_mem (i : Fin 5) :
    X i ^ ampleAxisPower i ∈ relativeAmpleMonomialIdeal R := by
  rw [X_pow_eq_monomial]
  have h : relativeAmpleGenerator R (.inl (ampleAxisVertex i)) ∈ relativeAmpleMonomialIdeal R :=
    Ideal.subset_span ⟨.inl (ampleAxisVertex i),rfl⟩
  change monomial (Finsupp.equivFunOnFinite.symm
    (fun j => (ampleVertexCharacter (ampleAxisVertex i) j).toNat)) (1 : R) ∈ relativeAmpleMonomialIdeal R at h
  have he : Finsupp.equivFunOnFinite.symm
      (fun j => (ampleVertexCharacter (ampleAxisVertex i) j).toNat) = Finsupp.single i (ampleAxisPower i) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [ampleVertexCharacter,ampleAxisVertex,ampleAxisPower]
  rwa [he] at h

theorem relativeOriginIdeal_pow_le_ampleMonomialIdeal [Nontrivial R] :
    (relativeNewtonOriginIdeal R)^90 ≤ relativeAmpleMonomialIdeal R := by
  rw [pow_idealOfVars_eq_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨d,hd,rfl⟩
  change d.degree = 90 at hd
  have hs : ∃ i, ampleAxisPower i ≤ d i := by
    by_contra! h
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show d i ≤ ampleAxisPower i - 1 by exact Nat.le_sub_one_of_lt (h i))
    have hSum : (∑ i : Fin 5, (ampleAxisPower i - 1)) = 89 := by decide
    rw [← Finsupp.degree_eq_sum,hSum] at hh
    omega
  obtain ⟨i,hi⟩ := hs
  refine Ideal.mem_of_dvd _ ?_ (relativeAmpleAxisPower_mem R i)
  rw [X_pow_eq_monomial,monomial_dvd_monomial]
  refine ⟨Or.inr ?_,dvd_refl (1 : R)⟩
  intro j
  by_cases h : j = i
  · simpa [h] using hi
  · simp [Finsupp.single_eq_of_ne h]

variable {R}

def relativeNewtonCorrectionVector (D : Fin 4 → BranchPolynomial R) : Fin 5 → RelativeNewtonCoordinates R :=
  ![0,rename branchNewtonIndex (D 0),rename branchNewtonIndex (D 1),
    rename branchNewtonIndex (D 2),rename branchNewtonIndex (D 3)]

theorem relativeNewtonCorrectionVector_quadratic (D : Fin 4 → BranchPolynomial R)
    (hD : ∀ i, (D i).IsHomogeneous 2) (i : Fin 5) :
    relativeNewtonCorrectionVector D i ∈ (relativeNewtonOriginIdeal R)^2 := by
  have h (b : Fin 4) : rename branchNewtonIndex (D b) ∈ (relativeNewtonOriginIdeal R)^2 := by
    apply (mem_pow_idealOfVars_iff 2 _).mpr
    intro d hd
    have hHomogeneous := (hD b).rename_isHomogeneous (f := branchNewtonIndex)
    by_contra! hd'
    exact (MvPolynomial.mem_support_iff.mp hd) (hHomogeneous.coeff_eq_zero (by omega))
  fin_cases i <;> simp [relativeNewtonCorrectionVector,h]

/-- The corrected original center and the relative toric center agree
on an étale neighborhood containing the whole origin section. -/
theorem relativeNewtonCenters_commonEtale [Nontrivial R] (D : Fin 4 → BranchPolynomial R)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    let U := relativeNewtonCorrectionVector D
    let J := relativeAmpleMonomialIdeal R
    ∃ d : RelativeNewtonCoordinates R, d - 1 ∈ relativeNewtonOriginIdeal R ∧
      let f := relativeCorrectionCenterMap U d
      let g := f.comp (quadraticSubstitution U).toRingHom
      f.Etale ∧ g.Etale ∧ (J.comap (quadraticSubstitution U).toRingHom).map g = J.map f ∧
      ∃ sectionEval : RelativeCorrectionCenterRing U d →+* R, sectionEval.comp f = eval (0 : Fin 5 → R) :=
  relativeCorrectionCenter_neighborhood _ (relativeNewtonCorrectionVector_quadratic D hD) _ 90
    (relativeOriginIdeal_pow_le_ampleMonomialIdeal R)

#print axioms relativeAmpleMonomialIdeal_map
#print axioms relativeOriginIdeal_pow_le_ampleMonomialIdeal
#print axioms relativeAmpleMonomialIdeal_le_origin
#print axioms relativeNewtonCenters_commonEtale

end
end Mumford.Cubic.Toric
