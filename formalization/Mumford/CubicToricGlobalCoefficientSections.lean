import Mumford.CubicToricGlobalCoefficientSupport
import Mumford.CubicToricRayHeightSections
import Mumford.CubicToricZeroPoleH2
import Mumford.CubicToricAmpleIdeal
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.SectionOverlap
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The ordinary base monomial bounds describe the genuine global
sections of the zero-pole coefficient sheaves on the Newton modification. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial
open OAI.AlgebraicGeometry.Quotients.FiniteDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev X := witnessNewtonScheme
private abbrev M (k : RayHeight.RayHeight) := RayHeight.witnessToricCoefficientModule k
private abbrev W (a : Fin 29) := openFace (maximalFace a)
private abbrev Wab (a b : Fin 29) := openFace (faceInter (maximalFace a) (maximalFace b))

private theorem covers (x : X) : ∃ a, x ∈ W a := by
  have hx : x ∈ iSup witnessNewtonMaximalOpens := witnessNewtonMaximalOpens_cover.symm ▸ trivial
  exact Opens.mem_iSup.mp hx

private theorem ray_mem_maximalFace (p : Fin 11) : ∃ a : Fin 29, p ∈ (maximalFace a).val := by
  revert p
  decide

private abbrev restrictTop (k : RayHeight.RayHeight) (a : Fin 29) :
    Γ(M k, ⊤) → Γ(M k, W a) :=
  (M k).presheaf.map (homOfLE (le_top : W a ≤ ⊤)).op

/-- Restriction of a global section gives the same Laurent polynomial
on every maximal chart. -/
theorem globalCoefficientExpansion_chart_independent (k : RayHeight.RayHeight)
    (s : Γ(M k, ⊤)) (a b : Fin 29) :
    RayHeight.toricCoefficientSectionExpansion k (maximalFace a) (restrictTop k a s) =
      RayHeight.toricCoefficientSectionExpansion k (maximalFace b) (restrictTop k b s) := by
  let T := faceInter (maximalFace a) (maximalFace b)
  let ha := faceInter_le_left (maximalFace a) (maximalFace b)
  let hb := faceInter_le_right (maximalFace a) (maximalFace b)
  rw [← RayHeight.toricCoefficientSectionExpansion_restrict k ha (restrictTop k a s),
    ← RayHeight.toricCoefficientSectionExpansion_restrict k hb (restrictTop k b s)]
  apply congrArg (RayHeight.toricCoefficientSectionExpansion k T)
  let pa : op (⊤ : X.Opens) ⟶ op (W a) := (homOfLE le_top).op
  let pb : op (⊤ : X.Opens) ⟶ op (W b) := (homOfLE le_top).op
  let qa : op (W a) ⟶ op (openFace T) := (homOfLE (openFace_le ha)).op
  let qb : op (W b) ⟶ op (openFace T) := (homOfLE (openFace_le hb)).op
  have he : pa ≫ qa = pb ≫ qb := Subsingleton.elim _ _
  have hc := congrArg (fun j : op (⊤ : X.Opens) ⟶ op (openFace T) => (M k).val.map j s) he
  exact ((M k).val.map_comp_apply pa qa s).symm.trans
    (hc.trans ((M k).val.map_comp_apply pb qb s))

/-- The allowable global Laurent polynomials on the original Newton
modification are exactly those satisfying the ray bounds on every ray. -/
theorem exists_globalCoefficientWithExpansion_iff (k : RayHeight.RayHeight)
    (g : LatticeCharacter →₀ ℂ) :
    (∃ s : Γ(M k, ⊤), ∀ a : Fin 29,
      RayHeight.toricCoefficientSectionExpansion k (maximalFace a) (restrictTop k a s) = g) ↔
    (∀ u ∈ g.support, ∀ p, RayHeight.heightThreshold k p ≤ characterPairing u p) := by
  constructor
  · rintro ⟨s,hs⟩ u hu p
    obtain ⟨a,ha⟩ := ray_mem_maximalFace p
    have hg := RayHeight.toricCoefficientSectionExpansion_support k (maximalFace a) (restrictTop k a s)
    rw [hs] at hg
    exact hg u hu p ha
  · intro hg
    have hLift (a : Fin 29) : ∃ x : Γ(M k, W a),
        RayHeight.toricCoefficientSectionExpansion k (maximalFace a) x = g :=
      RayHeight.exists_toricCoefficientSectionExpansion k (maximalFace a) g
        (fun u hu p _ => hg u hu p)
    choose x hx using hLift
    let hleft (a b : Fin 29) : Wab a b ≤ W a := openFace_le (faceInter_le_left _ _)
    let hright (a b : Fin 29) : Wab a b ≤ W b := openFace_le (faceInter_le_right _ _)
    have hInter (a b : Fin 29) : Wab a b = W a ⊓ W b :=
      (witnessNewtonMaximalOpens_inter a b).symm
    have hCompat (a b : Fin 29) :
        (M k).presheaf.map (homOfLE (hleft a b)).op (x a) =
          (M k).presheaf.map (homOfLE (hright a b)).op (x b) := by
      apply RayHeight.toricCoefficientSectionExpansion_injective k (faceInter (maximalFace a) (maximalFace b))
      rw [RayHeight.toricCoefficientSectionExpansion_restrict k (faceInter_le_left _ _),
        RayHeight.toricCoefficientSectionExpansion_restrict k (faceInter_le_right _ _), hx, hx]
    obtain ⟨s,hs⟩ := (SectionOverlap.Construction.SectionOverlapGluing.glue
      (X := X) (M k) W covers Wab hleft hright hInter x hCompat).exists
    refine ⟨s.app ⊤ (1 : Γ(X,⊤)), fun a => ?_⟩
    have hn := (PresheafOfModules.naturality_apply s.val
      (homOfLE (le_top : W a ≤ ⊤)).op (1 : Γ(X,⊤))).symm
    change restrictTop k a (s.app ⊤ (1 : Γ(X,⊤))) =
      s.app (W a) ((X.presheaf.map (homOfLE (le_top : W a ≤ ⊤)).op) (1 : Γ(X,⊤))) at hn
    have hOne : (X.presheaf.map (homOfLE (le_top : W a ≤ ⊤)).op) (1 : Γ(X,⊤)) = 1 :=
      map_one (X.presheaf.map (homOfLE (le_top : W a ≤ ⊤)).op).hom
    rw [hOne, hs a] at hn
    rw [hn,hx]

theorem exists_zeroPoleGlobalCoefficientWithExpansion_iff (k : Fin 6)
    (g : LatticeCharacter →₀ ℂ) :
    (∃ s : Γ(zeroPoleCoefficient k, ⊤), ∀ a : Fin 29,
      RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight k) (maximalFace a)
        (restrictTop (zeroPoleHeight k) a s) = g) ↔
      (∀ u ∈ g.support, ∀ i, ordinaryCoefficientBound k i ≤ u i) := by
  rw [exists_globalCoefficientWithExpansion_iff]
  simp only [zeroPoleHeight_cast, zeroPole_globalCharacter_iff]

/-- The ordinary four-wedge or volume coefficient is a polynomial
after dividing out the product of the old coordinates that are
ordinary differentials in that wedge. -/
theorem exists_ordinaryCoefficientPolynomial (k : Fin 6) (g : LatticeCharacter →₀ ℂ)
    (hg : ∀ u ∈ g.support, ∀ i, ordinaryCoefficientBound k i ≤ u i) :
    ∃ P : NewtonAmbientRing,
      ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound k) * P) =
        AddMonoidAlgebra.ofCoeff g := by
  classical
  let a : LatticeCharacter := ordinaryCoefficientBound k
  let P : NewtonAmbientRing := ∑ u ∈ g.support, C (g u) * ambientCharacterMonomial (u - a)
  refine ⟨P,?_⟩
  have ha (j : Fin 5) : 0 ≤ a j := by
    dsimp only [a,ordinaryCoefficientBound]
    split <;> omega
  have hC (c : ℂ) : ambientToLaurent (C c) = AddMonoidAlgebra.single 0 c := by
    change AddMonoidAlgebra.mapDomain integerCharacterOfExponents (AddMonoidAlgebra.single 0 c) = _
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  rw [map_mul, ambientToLaurent_characterMonomial a ha]
  simp only [P, map_sum, map_mul, Finset.mul_sum]
  calc
    _ = ∑ u ∈ g.support, AddMonoidAlgebra.single u (g u) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hu' (j : Fin 5) : 0 ≤ (u - a) j := sub_nonneg.mpr (hg u hu j)
      have hSum : a + (u - a) = u := by abel
      rw [hC, ambientToLaurent_characterMonomial _ hu', ← mul_assoc,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero,
        hSum, one_mul, mul_one]
    _ = _ := by
      apply AddMonoidAlgebra.coeff_injective
      simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_ofCoeff]
      exact g.sum_single

/-- Every section on the actual Newton modification has one polynomial
coefficient in the ordinary base frame. Its expansion is independent of
the chosen affine chart. -/
theorem existsUnique_zeroPoleOrdinaryCoefficient (k : Fin 6)
    (s : Γ(zeroPoleCoefficient k, ⊤)) :
    ∃! P : NewtonAmbientRing, ∀ a : Fin 29,
      RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight k) (maximalFace a)
        (restrictTop (zeroPoleHeight k) a s) =
      (ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound k) * P)).coeff := by
  let B := ordinaryCoefficientBound k
  let g := RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight k)
    (maximalFace 0) (restrictTop (zeroPoleHeight k) 0 s)
  have hs (a : Fin 29) :
      RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight k) (maximalFace a)
        (restrictTop (zeroPoleHeight k) a s) = g :=
    globalCoefficientExpansion_chart_independent (zeroPoleHeight k) s a 0
  have hg := (exists_zeroPoleGlobalCoefficientWithExpansion_iff k g).mp ⟨s,hs⟩
  obtain ⟨P,hP⟩ := exists_ordinaryCoefficientPolynomial k g hg
  have hP' : (ambientToLaurent (ambientCharacterMonomial B * P)).coeff = g :=
    congrArg AddMonoidAlgebra.coeff hP
  refine ⟨P,fun a => (hs a).trans hP'.symm,?_⟩
  intro Q hQ
  have he := hQ 0
  change g = (ambientToLaurent (ambientCharacterMonomial B * Q)).coeff at he
  have hEq : ambientCharacterMonomial B * Q = ambientCharacterMonomial B * P :=
    ambientToLaurent_injective (AddMonoidAlgebra.coeff_injective (he.symm.trans hP'.symm))
  have hB (i : Fin 5) : 0 ≤ B i := by
    dsimp only [B,ordinaryCoefficientBound]
    split <;> omega
  have hn : ambientCharacterMonomial B ≠ 0 := by
    intro h
    have h' := ambientToLaurent_characterMonomial B hB
    rw [h,map_zero] at h'
    have hz := congrArg (fun f : LaurentRing => f.coeff B) h'
    exact zero_ne_one (by
      simpa only [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_single,
        Finsupp.zero_apply, Finsupp.single_eq_same] using hz)
  exact mul_left_cancel₀ hn hEq

/-- Every ordinary polynomial coefficient gives a unique actual
section with that coefficient on the Newton modification. -/
theorem existsUnique_zeroPoleSectionOfPolynomial (k : Fin 6) (P : NewtonAmbientRing) :
    ∃! s : Γ(zeroPoleCoefficient k, ⊤), ∀ a : Fin 29,
      RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight k) (maximalFace a)
        (restrictTop (zeroPoleHeight k) a s) =
      (ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound k) * P)).coeff := by
  classical
  let B := ordinaryCoefficientBound k
  let g := (ambientToLaurent (ambientCharacterMonomial B * P)).coeff
  have hB (i : Fin 5) : 0 ≤ B i := by
    dsimp only [B,ordinaryCoefficientBound]
    split <;> omega
  have hg (u : LatticeCharacter) (hu : u ∈ g.support) (i : Fin 5) : B i ≤ u i := by
    change u ∈ (ambientToLaurent (ambientCharacterMonomial B * P)).coeff.support at hu
    rw [map_mul, ambientToLaurent_characterMonomial B hB] at hu
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp
      (AddMonoidAlgebra.support_coeff_single_mul_subset (ambientToLaurent P) 1 B hu)
    change v ∈ (Finsupp.mapDomain integerCharacterOfExponents
      (show AddMonoidAlgebra ℂ (Fin 5 →₀ ℕ) from P).coeff).support at hv
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
    rw [← he, ← hd]
    exact le_add_of_nonneg_right (Int.natCast_nonneg (d i))
  obtain ⟨s,hs⟩ := (exists_zeroPoleGlobalCoefficientWithExpansion_iff k g).2 hg
  refine ⟨s,hs,?_⟩
  intro x hx
  let C : TopCat.Sheaf AddCommGrpCat X :=
    (SheafOfModules.toSheaf X.ringCatSheaf).obj (zeroPoleCoefficient k)
  have hW : (⊤ : X.Opens) ≤ ⨆ a, W a := witnessNewtonMaximalOpens_cover.symm.le
  apply C.eq_of_locally_eq' W ⊤ (fun a => homOfLE (le_top : W a ≤ ⊤)) hW
  intro a
  apply RayHeight.toricCoefficientSectionExpansion_injective (zeroPoleHeight k) (maximalFace a)
  exact (hx a).trans (hs a).symm

/-- Gluing the ordinary polynomial coefficient is an isomorphism of
additive groups. This identifies the degree-four and degree-five
global sections before taking their exterior differential. -/
def zeroPoleSectionOfPolynomialAddEquiv (k : Fin 6) :
    NewtonAmbientRing ≃+ Γ(zeroPoleCoefficient k, ⊤) := by
  let f (P : NewtonAmbientRing) : Γ(zeroPoleCoefficient k, ⊤) :=
    (existsUnique_zeroPoleSectionOfPolynomial k P).exists.choose
  have hf (P : NewtonAmbientRing) :=
    (existsUnique_zeroPoleSectionOfPolynomial k P).exists.choose_spec
  change ∀ P a, RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight k) (maximalFace a)
    (restrictTop (zeroPoleHeight k) a (f P)) =
    (ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound k) * P)).coeff at hf
  let e : NewtonAmbientRing ≃ Γ(zeroPoleCoefficient k, ⊤) := Equiv.ofBijective f (by
    constructor
    · intro P Q h
      obtain ⟨R,_,hR⟩ := existsUnique_zeroPoleOrdinaryCoefficient k (f Q)
      apply (hR P ?_).trans (hR Q (hf Q)).symm
      rw [← h]
      exact hf P
    · intro s
      obtain ⟨P,hP⟩ := (existsUnique_zeroPoleOrdinaryCoefficient k s).exists
      obtain ⟨t,_,ht⟩ := existsUnique_zeroPoleSectionOfPolynomial k P
      exact ⟨P,(ht (f P) (hf P)).trans (ht s hP).symm⟩)
  refine ⟨e,fun P Q => ?_⟩
  change f (P + Q) = f P + f Q
  obtain ⟨s,_,hs⟩ := existsUnique_zeroPoleSectionOfPolynomial k (P + Q)
  apply (hs (f (P + Q)) (hf (P + Q))).trans
  symm
  apply hs
  intro a
  have hr : restrictTop (zeroPoleHeight k) a (f P + f Q) =
      restrictTop (zeroPoleHeight k) a (f P) + restrictTop (zeroPoleHeight k) a (f Q) :=
    map_add ((M (zeroPoleHeight k)).val.map (homOfLE (le_top : W a ≤ ⊤)).op).hom _ _
  rw [hr,map_add,hf P,hf Q,mul_add,map_add,AddMonoidAlgebra.coeff_add]

theorem zeroPoleSectionOfPolynomialAddEquiv_expansion (k : Fin 6) (P : NewtonAmbientRing)
    (a : Fin 29) :
    RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight k) (maximalFace a)
        (restrictTop (zeroPoleHeight k) a (zeroPoleSectionOfPolynomialAddEquiv k P)) =
      (ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound k) * P)).coeff := by
  unfold zeroPoleSectionOfPolynomialAddEquiv
  exact (existsUnique_zeroPoleSectionOfPolynomial k P).exists.choose_spec a

#print axioms exists_zeroPoleGlobalCoefficientWithExpansion_iff
#print axioms exists_ordinaryCoefficientPolynomial
#print axioms existsUnique_zeroPoleOrdinaryCoefficient
#print axioms existsUnique_zeroPoleSectionOfPolynomial
#print axioms zeroPoleSectionOfPolynomialAddEquiv

end
end Mumford.Cubic.Toric
