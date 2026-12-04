import HodgeComputer.Constructions.CechDeRham.PurityCech
import HodgeComputer.Constructions.CechDeRham.PurityLocal
import HodgeComputer.Constructions.CechDeRham.PermRegularTools
import Mathlib.Basic.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Kaehler.Polynomial

/-! Algebraic de Rham purity on the five-dimensional affine coefficient
chart at either marked point of the cubic. -/

namespace MumfordHodgeComputer.CubicAffinePointPurity

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham MvPolynomial TopologicalSpace

noncomputable section

private theorem translatedCoordinates_permRegular (n : ℕ) (a : Fin n → ℂ) :
    IsPermRegular (MvPolynomial (Fin n) ℂ) (fun i => X i - C (a i)) := by
  induction n with
  | zero =>
    intro S i
    exact Fin.elim0 i
  | succ n ih =>
    let A := MvPolynomial (Fin n) ℂ
    let p : Polynomial A := Polynomial.X - Polynomial.C (C (a (Fin.last n)))
    have hp : p.Monic := Polynomial.monic_X_sub_C _
    let v : Fin n → A := fun i => X i - C (a i.castSucc)
    have hV : IsPermRegular A v := ih _
    let e := (finSuccEquiv ℂ n).symm.trans (renameEquiv ℂ (finRotate (n+1)).symm)
    have h := (hV.snoc_monic hp).ringEquiv e.toRingEquiv
    have he : e ∘ Fin.snoc (fun i => Polynomial.C (v i)) p = fun i => X i - C (a i) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hx : (finSuccEquiv ℂ n).symm (Polynomial.X : Polynomial A) = X 0 :=
          (finSuccEquiv ℂ n).symm_apply_eq.mpr (finSuccEquiv_X_zero (R := ℂ) (n := n)).symm
        have he0 : (finRotate (n+1)).symm 0 = Fin.last n :=
          (finRotate (n+1)).symm_apply_eq.mpr (finRotate_last (n := n)).symm
        simp only [Function.comp_apply,Fin.snoc_last,p,e,AlgEquiv.trans_apply,map_sub,hx,
          renameEquiv_apply,rename_X,he0]
        rw [show (finSuccEquiv ℂ n).symm (Polynomial.C (C (a (Fin.last n)))) = C (a (Fin.last n)) from
          (finSuccEquiv ℂ n).symm_apply_eq.mpr ((finSuccEquiv ℂ n).commutes _).symm]
        rw [rename_C]
      · have hx : (finSuccEquiv ℂ n).symm (Polynomial.C (X j) : Polynomial A) = X j.succ :=
          (finSuccEquiv ℂ n).symm_apply_eq.mpr (finSuccEquiv_X_succ (R := ℂ) (j := j)).symm
        have heJ : (finRotate (n+1)).symm j.succ = j.castSucc := by
          apply (finRotate (n+1)).symm_apply_eq.mpr
          ext
          rw [finRotate_of_lt (by simp)]
          rfl
        simp only [Function.comp_apply,Fin.snoc_castSucc,v,e,AlgEquiv.trans_apply,
          map_sub,hx,renameEquiv_apply,rename_X,heJ]
        rw [show (finSuccEquiv ℂ n).symm (Polynomial.C (C (a j.castSucc))) = C (a j.castSucc) from
          (finSuccEquiv ℂ n).symm_apply_eq.mpr ((finSuccEquiv ℂ n).commutes _).symm]
        rw [rename_C]
    exact he ▸ h

/-- The ordinary supported algebraic de Rham complex at a point of the
affine five-space has zero cohomology below degree ten. The support is
given by the actual five translated coordinate functions. -/
theorem affineCubicPoint_supportedDeRham_subsingleton (a : Fin 5 → ℂ) (n : ℕ) (hn : n < 10) :
    Subsingleton ((algCechDeRhamBicomplex ℂ (MvPolynomial (Fin 5) ℂ)
      (fun i => X i - C (a i))).tot.H (Int.ofNat n)) := by
  classical
  let E : Fin 5 ⊕ Empty ≃ Fin 5 := Equiv.sumEmpty _ _
  let : LinearOrder (Fin 5 ⊕ Empty) := linearOrderOfSTO WellOrderingRel
  let B := (KaehlerDifferential.mvPolynomialBasis ℂ (Fin 5)).reindex E.symm
  refine algCechDeRhamBicomplex_tot_H_subsingleton (translatedCoordinates_permRegular 5 a) B ?_ n hn
  intro i
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, KaehlerDifferential.mvPolynomialBasis_apply,
    map_sub, show C (a i) = algebraMap ℂ (MvPolynomial (Fin 5) ℂ) (a i) from rfl,
    Derivation.map_algebraMap,sub_zero]
  rfl

#print axioms affineCubicPoint_supportedDeRham_subsingleton

private abbrev R := MvPolynomial (Fin 5) ℂ
private abbrev A := Spec (CommRingCat.of R)
private abbrev sA : A ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

/-- The spectrum-wide coordinate functions, given the usual
identification of its global functions with the polynomial ring. -/
def affineChartSectionEquiv : R ≃ₐ[ℂ] Sec sA ⊤ where
  toRingEquiv := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  commutes' z := DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap ℂ R)))) z

def affinePointPuncture (a : Fin 5 → ℂ) : A.Opens :=
  basicOpenSup sA (fun i => affineChartSectionEquiv (X i - C (a i)))

private theorem translatedCoordinateIdeal_eq_evaluationKernel (a : Fin 5 → ℂ) :
    Ideal.span (Set.range (fun i => X i - C (a i))) = RingHom.ker (eval a) := by
  let I : Ideal R := Ideal.span (Set.range (fun i => X i - C (a i)))
  let q := Ideal.Quotient.mk I
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    simp [RingHom.mem_ker]
  · intro H hH
    have hX (i : Fin 5) : q (X i) = q (C (a i)) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    have hq : q.comp (C.comp (eval a)) = q := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        simpa only [RingHom.comp_apply,eval_X] using (hX i).symm
    have hz := DFunLike.congr_fun hq H
    change q (C (eval a H)) = q H at hz
    rw [RingHom.mem_ker.mp hH,map_zero,map_zero] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz.symm

def affineEvaluationPoint (a : Fin 5 → ℂ) : A :=
  ⟨RingHom.ker (eval a),RingHom.ker_isPrime (eval a)⟩

theorem mem_affinePointPuncture_iff (a : Fin 5 → ℂ) (x : A) :
    x ∈ affinePointPuncture a ↔ x ≠ affineEvaluationPoint a := by
  classical
  have hOpen (i : Fin 5) :
      A.basicOpen (secToΓ sA ⊤ (affineChartSectionEquiv (X i - C (a i)))) =
        PrimeSpectrum.basicOpen (X i - C (a i)) := basicOpen_eq_of_affine _
  have hMem : x ∈ affinePointPuncture a ↔ ∃ i, X i - C (a i) ∉ x.asIdeal := by
    change (x ∈ (⨆ i, A.basicOpen (secToΓ sA ⊤ (affineChartSectionEquiv (X i - C (a i)))) :
      Opens A)) ↔ _
    rw [Opens.mem_iSup]
    exact exists_congr (fun i => by rw [hOpen i]; rfl)
  rw [hMem]
  constructor
  · rintro ⟨i,hi⟩ rfl
    apply hi
    change X i - C (a i) ∈ RingHom.ker (eval a)
    simp [RingHom.mem_ker]
  · intro hx
    by_contra! h
    apply hx
    have hle : RingHom.ker (eval a) ≤ x.asIdeal := by
      rw [← translatedCoordinateIdeal_eq_evaluationKernel a,Ideal.span_le]
      rintro _ ⟨i,rfl⟩
      exact h i
    have hM : (RingHom.ker (eval a)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective (eval a) (fun c => ⟨C c,eval_C c⟩)
    exact PrimeSpectrum.ext (hM.eq_of_le x.isPrime.ne_top hle).symm

/-- The ordinary supported cohomology on the actual affine scheme
vanishes in the same range as the translated polynomial complex. -/
theorem affineCubicPoint_schemeSupportedDeRham_subsingleton (a : Fin 5 → ℂ)
    (hA : Nonempty (FinAffineCover A)) (hU : Nonempty (FinAffineCover (affinePointPuncture a).toScheme))
    (n : ℤ) (hn : n < 10) :
    Subsingleton (H_dR_support (j := (affinePointPuncture a).ι) (sX := sA) rfl hA hU n) := by
  classical
  let S := Sec sA ⊤
  let e := affineChartSectionEquiv
  let : Algebra R S := e.toRingHom.toAlgebra
  let : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
  let eR : R ≃ₐ[R] S := { toRingEquiv := e.toRingEquiv, commutes' := fun _ => rfl }
  let : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv eR
  let t (i : Fin 5) : S := e (X i - C (a i))
  have hreg : IsPermRegular S t := (translatedCoordinates_permRegular 5 a).ringEquiv e.toRingEquiv
  let E : Fin 5 ⊕ Empty ≃ Fin 5 := Equiv.sumEmpty _ _
  let : LinearOrder (Fin 5 ⊕ Empty) := linearOrderOfSTO WellOrderingRel
  let B := (KaehlerDifferential.mvPolynomialBasis ℂ (Fin 5)).reindex E.symm
  let b := (B.baseChange S).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ R S)
  have hB (i : Fin 5) : B (Sum.inl i) =
      KaehlerDifferential.D ℂ R (X i - C (a i)) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, KaehlerDifferential.mvPolynomialBasis_apply,
      map_sub, show C (a i) = algebraMap ℂ R (a i) from rfl, Derivation.map_algebraMap,sub_zero]
    rfl
  have hb (i : Fin 5) : b (Sum.inl i) = KaehlerDifferential.D ℂ S (t i) := by
    simp only [b,Module.Basis.map_apply,Module.Basis.baseChange_apply,hB]
    exact ((LinearEquiv.symm_apply_eq _).mp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℂ R S (X i - C (a i)))).symm
  exact H_dR_support_vanish_of_permRegular_affine sA (isAffineOpen_top A)
    t hreg b hb rfl hA hU n (by simpa using hn)

#print axioms affineCubicPoint_schemeSupportedDeRham_subsingleton
#print axioms mem_affinePointPuncture_iff

private theorem affineSupport_subsingleton_of_morphism_eq {Y : Scheme}
    [Y.IsSeparated] {sY : Y ⟶ Spec (CommRingCat.of ℂ)} {i j : Y ⟶ A}
    (h : i = j) (hi : i ≫ sA = sY) (hj : j ≫ sA = sY)
    (hA : Nonempty (FinAffineCover A)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ)
    (hv : Subsingleton (H_dR_support (j := i) hi hA hY n)) :
    Subsingleton (H_dR_support (j := j) hj hA hY n) := by
  subst j
  exact hv

set_option maxHeartbeats 1300000 in
/-- Excision and the support sequence remove both affine marked points
in the same degree range, using the purity theorem at one point at a time. -/
theorem affineCubicTwoPoints_schemeSupportedDeRham_subsingleton (a b : Fin 5 → ℂ)
    (hab : affineEvaluationPoint a ≠ affineEvaluationPoint b) (n : ℤ) (hn : n < 10) :
    let U := affinePointPuncture a
    let V := affinePointPuncture b
    ∀ (hA : Nonempty (FinAffineCover A)) (hU : Nonempty (FinAffineCover U.toScheme))
      (hV : Nonempty (FinAffineCover V.toScheme)) (hW : Nonempty (FinAffineCover (V ⊓ U).toScheme)),
      Subsingleton (H_dR_support (j := (V ⊓ U).ι) (sX := sA) rfl hA hW n) := by
  let U := affinePointPuncture a
  let V := affinePointPuncture b
  let W := V ⊓ U
  change ∀ (hA : Nonempty (FinAffineCover A)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme)) (hW : Nonempty (FinAffineCover W.toScheme)),
      Subsingleton (H_dR_support (j := W.ι) (sX := sA) rfl hA hW n)
  intro hA hU hV hW
  have hCov : V ⊔ U = ⊤ := by
    apply le_antisymm le_top
    intro x _
    apply Opens.mem_sup.mpr
    by_cases hx : x = affineEvaluationPoint a
    · exact Or.inl ((mem_affinePointPuncture_iff b x).mpr (fun hy => hab (hx.symm.trans hy)))
    · exact Or.inr ((mem_affinePointPuncture_iff a x).mpr hx)
  let i : W.toScheme ⟶ U.toScheme := A.homOfLE (inf_le_right : W ≤ U)
  have hi : i ≫ U.ι = W.ι := Scheme.homOfLE_ι A inf_le_right
  have hiS : i ≫ (U.ι ≫ sA) = W.ι ≫ sA := by rw [← Category.assoc,hi]
  let e := H_dR_support_excision sA hCov hA hV hU hW n
  have h₀ := affineCubicPoint_schemeSupportedDeRham_subsingleton a hA hU n hn
  have h₁ : Subsingleton (H_dR_support (j := i) hiS hU hW n) := by
    exact e.toEquiv.subsingleton_congr.mp
      (affineCubicPoint_schemeSupportedDeRham_subsingleton b hA hV n hn)
  have hS : (i ≫ U.ι) ≫ sA = W.ι ≫ sA := congrArg (fun p => p ≫ sA) hi
  exact affineSupport_subsingleton_of_morphism_eq hi hS rfl hA hW n
    (H_dR_support_vanish_of_strat (jU := U.ι) (jW := i) (sX := sA)
      (sU := U.ι ≫ sA) (sW := W.ι ≫ sA) rfl hiS hA hU hW n h₀ h₁)

#print axioms affineCubicTwoPoints_schemeSupportedDeRham_subsingleton

end

end MumfordHodgeComputer.CubicAffinePointPurity
