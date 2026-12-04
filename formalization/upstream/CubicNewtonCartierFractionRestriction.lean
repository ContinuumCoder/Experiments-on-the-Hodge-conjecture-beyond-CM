import MumfordUpstream.CubicNewtonCartierSectionRestriction
import MumfordUpstream.CubicNewtonFaceExteriorToTorus
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Actual Cartier sections on the Newton modification agree across
an affine-face inclusion when their intrinsic rational forms agree
on the common dense Laurent torus. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev Z := Over.mk witnessNewtonToComplex
private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)
private abbrev T := CommAlgCat.of ℂ LaurentRing

local instance newtonBoundaryFractionAlgebra (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

private abbrev toTorus (S : NewtonFace) := CommAlgCat.ofHom (newtonFaceSectionToLaurent S)

private theorem toTorus_restrict_apply {S U : NewtonFace} (h : S ≤ U) (x : R U) :
    newtonFaceSectionToLaurent S (witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op x) =
    newtonFaceSectionToLaurent U x := by
  have he := ConcreteCategory.congr_hom (faceSectionRingIso_restrict h) x
  change (faceSectionRingIso S).hom (witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op x) =
    rayRingRestriction h ((faceSectionRingIso U).hom x) at he
  change rayRingToLaurent S ((faceSectionRingIso S).hom
    (witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op x)) =
      rayRingToLaurent U ((faceSectionRingIso U).hom x)
  rw [he]
  exact DFunLike.congr_fun (rayRingToLaurent_restrict h) ((faceSectionRingIso U).hom x)

private theorem toTorus_restrict {S U : NewtonFace} (h : S ≤ U) :
    CommAlgCat.ofHom (sectionRestriction Z (homOfLE (openFace_le h)).op) ≫ toTorus S = toTorus U :=
  CommAlgCat.hom_ext (AlgHom.ext (toTorus_restrict_apply h))

private theorem newtonExceptionalLaurent_isUnit (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) :
    IsUnit (newtonFaceSectionToLaurent S (newtonExceptionalSection S a ha)) := by
  let e := (faceSectionRingIso S).commRingCatIsoToRingEquiv
  let p := faceHeightMonomial a exceptionalBoundaryHeight S ha
  let u := chartHeightCharacter a exceptionalBoundaryHeight
  change IsUnit (rayRingToLaurent S (e (e.symm p)))
  rw [RingEquiv.apply_symm_apply]
  have he : rayRingToLaurent S p = AddMonoidAlgebra.single u 1 := by
    simp only [p, u, faceHeightMonomial, rayRingToLaurent,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      canonicalCharacterInclusion, faceHeightExponent]
    rfl
  rw [he]
  refine ⟨⟨AddMonoidAlgebra.single u 1, AddMonoidAlgebra.single (-u) 1, ?_, ?_⟩, rfl⟩
  · simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  · simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

private def newtonExceptionalLaurentUnit (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) : LaurentRingˣ :=
  (newtonExceptionalLaurent_isUnit S a ha).unit

private theorem newtonExceptionalLaurentUnit_val (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) :
    (newtonExceptionalLaurentUnit S a ha).val =
      newtonFaceSectionToLaurent S (newtonExceptionalSection S a ha) :=
  (newtonExceptionalLaurent_isUnit S a ha).unit_spec

/-- The native fraction of an actual Newton affine logarithmic section. -/
def newtonExceptionalLogFraction (q : ℕ) (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha)) :
    Forms T q :=
  ((newtonExceptionalLaurentUnit S a ha)⁻¹).val • formsMap (toTorus S) q w.val

theorem newtonExceptionalLogFraction_formula (q : ℕ) (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha))
    (u : LaurentRingˣ) (hu : u.val = newtonFaceSectionToLaurent S (newtonExceptionalSection S a ha)) :
    newtonExceptionalLogFraction q S a ha w =
      (u⁻¹).val • formsMap (CommAlgCat.ofHom (newtonFaceSectionToLaurent S)) q w.val := by
  have hU : newtonExceptionalLaurentUnit S a ha = u :=
    Units.ext ((newtonExceptionalLaurentUnit_val S a ha).trans hu.symm)
  unfold newtonExceptionalLogFraction
  rw [hU]

theorem newtonExceptionalLogFraction_add (q : ℕ) (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) (w v : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha)) :
    newtonExceptionalLogFraction q S a ha (w + v) =
      newtonExceptionalLogFraction q S a ha w + newtonExceptionalLogFraction q S a ha v := by
  simp only [newtonExceptionalLogFraction, Submodule.coe_add, map_add, smul_add]

theorem newtonExceptionalLogFraction_smul (q : ℕ) (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) (r : R S) (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha)) :
    newtonExceptionalLogFraction q S a ha (r • w) =
      newtonFaceSectionToLaurent S r • newtonExceptionalLogFraction q S a ha w := by
  unfold newtonExceptionalLogFraction
  rw [Submodule.coe_smul, formsMap_smul]
  exact smul_comm _ _ _

/-- The native numerator on a Newton face is determined by its
fraction in the common torus. -/
theorem newtonExceptionalLogFraction_injective (q : ℕ) (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) :
    Function.Injective (newtonExceptionalLogFraction q S a ha) := by
  intro w v he
  let u := newtonExceptionalLaurentUnit S a ha
  have h := congrArg (u.val • ·) he
  change u.val • (u⁻¹).val • formsMap (toTorus S) q w.val =
    u.val • (u⁻¹).val • formsMap (toTorus S) q v.val at h
  simp only [smul_smul, Units.mul_inv, one_smul] at h
  exact Subtype.ext ((newtonFaceExteriorToLaurent_injective S q) h)

/-- Equality of actual native fractions on the common Laurent torus
gives equality of the Cartier log sections after restriction. -/
theorem newtonExceptionalLogSection_restrict_of_fraction_eq (q : ℕ) {S U : NewtonFace} (h : S ≤ U)
    (a b : Fin 29) (ha : U ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection U a ha))
    (v : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S b hb))
    (he : newtonExceptionalLogFraction q U a ha w = newtonExceptionalLogFraction q S b hb v) :
    (newtonExceptionalLogForms q).val.map (homOfLE (openFace_le h)).op
      (newtonExceptionalLogSection q U a ha w) = newtonExceptionalLogSection q S b hb v := by
  apply newtonExceptionalLogSection_restrict q h a b ha hb w v
  dsimp only
  let f := (homOfLE (openFace_le h)).op
  let : Algebra (R U) (R S) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R U) (R S) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  let u := newtonExceptionalSectionUnit S a b (h.trans ha) hb
  let A := newtonExceptionalLaurentUnit U a ha
  let B := newtonExceptionalLaurentUnit S b hb
  have hunit : A.val = newtonFaceSectionToLaurent S u.val * B.val := by
    rw [newtonExceptionalLaurentUnit_val, newtonExceptionalLaurentUnit_val, ← map_mul]
    have hu := (newtonExceptionalSection_restrict h a ha).trans
      (newtonExceptionalSection_transition S a b (h.trans ha) hb)
    exact (toTorus_restrict_apply h (newtonExceptionalSection U a ha)).symm.trans
      (congrArg (newtonFaceSectionToLaurent S) hu)
  have hf :=
    congrArg (A.val • ·) he
  change A.val • (A⁻¹).val • formsMap (toTorus U) q w.val =
    A.val • (B⁻¹).val • formsMap (toTorus S) q v.val at hf
  rw [smul_smul, Units.mul_inv, one_smul, smul_smul, hunit,
    mul_assoc, Units.mul_inv, mul_one] at hf
  apply newtonFaceExteriorToLaurent_injective S q
  change formsMap (toTorus S) q (coefficientExteriorMap ℂ (R U) (R S) q w.val) =
    formsMap (toTorus S) q (u.val • v.val)
  have hc : coefficientExteriorMap ℂ (R U) (R S) q w.val =
      formsMap (CommAlgCat.ofHom (sectionRestriction Z f)) q w.val :=
    (sectionCoefficientExterior_eq Z f q w.val).symm
  rw [hc, ← formsMap_comp, toTorus_restrict h, formsMap_smul]
  exact hf

/-- The restriction of the native numerator with the same choice of
maximal chart, expressed in the literal smaller section ring. -/
def newtonExceptionalLogNumeratorRestriction (q : ℕ) {S U : NewtonFace} (h : S ≤ U)
    (a : Fin 29) (ha : U ≤ maximalFace a)
    (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection U a ha)) :
    logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a (h.trans ha)) := by
  let f := (homOfLE (openFace_le h)).op
  let : Algebra (R U) (R S) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R U) (R S) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  let t := newtonExceptionalSection U a ha
  let n := logNumeratorRestriction (K := ℂ) (B := R S) q t w
  refine ⟨n.val,?_⟩
  have hn := n.property
  change n.val ∈ logNumeratorLattice (K := ℂ) q (sectionRestriction Z f t) at hn
  have ht : sectionRestriction Z f t = newtonExceptionalSection S a (h.trans ha) :=
    newtonExceptionalSection_restrict h a ha
  rwa [ht] at hn

theorem newtonExceptionalLogFraction_restrict (q : ℕ) {S U : NewtonFace} (h : S ≤ U)
    (a : Fin 29) (ha : U ≤ maximalFace a)
    (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection U a ha)) :
    newtonExceptionalLogFraction q S a (h.trans ha)
      (newtonExceptionalLogNumeratorRestriction q h a ha w) =
    newtonExceptionalLogFraction q U a ha w := by
  let f := (homOfLE (openFace_le h)).op
  let : Algebra (R U) (R S) := (sectionRestriction Z f).toRingHom.toAlgebra
  let : IsScalarTower ℂ (R U) (R S) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
  have hu : newtonExceptionalLaurentUnit S a (h.trans ha) = newtonExceptionalLaurentUnit U a ha := by
    apply Units.ext
    rw [newtonExceptionalLaurentUnit_val, newtonExceptionalLaurentUnit_val, ← newtonExceptionalSection_restrict h a ha]
    exact toTorus_restrict_apply h (newtonExceptionalSection U a ha)
  unfold newtonExceptionalLogFraction
  rw [hu]
  apply congrArg (((newtonExceptionalLaurentUnit U a ha)⁻¹).val • ·)
  change formsMap (toTorus S) q (coefficientExteriorMap ℂ (R U) (R S) q w.val) =
    formsMap (toTorus U) q w.val
  have hc : coefficientExteriorMap ℂ (R U) (R S) q w.val =
      formsMap (CommAlgCat.ofHom (sectionRestriction Z f)) q w.val :=
    (sectionCoefficientExterior_eq Z f q w.val).symm
  rw [hc, ← formsMap_comp, toTorus_restrict h]

/-- The two actual restrictions to a common affine face agree as
sections whenever their original differential forms on the torus agree. -/
theorem newtonExceptionalLogSection_overlap_of_fraction_eq (q : ℕ) {S U V : NewtonFace}
    (hS : S ≤ U) (hV : S ≤ V) (a b : Fin 29)
    (ha : U ≤ maximalFace a) (hb : V ≤ maximalFace b)
    (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection U a ha))
    (v : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection V b hb))
    (he : newtonExceptionalLogFraction q U a ha w = newtonExceptionalLogFraction q V b hb v) :
    (newtonExceptionalLogForms q).val.map (homOfLE (openFace_le hS)).op
      (newtonExceptionalLogSection q U a ha w) =
    (newtonExceptionalLogForms q).val.map (homOfLE (openFace_le hV)).op
      (newtonExceptionalLogSection q V b hb v) := by
  let x := newtonExceptionalLogNumeratorRestriction q hS a ha w
  have hx : newtonExceptionalLogFraction q S a (hS.trans ha) x =
      newtonExceptionalLogFraction q U a ha w := newtonExceptionalLogFraction_restrict q hS a ha w
  exact (newtonExceptionalLogSection_restrict_of_fraction_eq q hS a a ha (hS.trans ha) w x hx.symm).trans
    (newtonExceptionalLogSection_restrict_of_fraction_eq q hV b a hb (hS.trans ha) v x
      (he.symm.trans hx.symm)).symm

/-- Compatible Laurent fractions on all maximal affine Newton charts
give a unique global section of the actual Cartier logarithmic sheaf. -/
theorem existsUnique_newtonCartierLogSection_of_fraction_eq (q : ℕ)
    (w : ∀ a : Fin 29, logNumeratorLattice (K := ℂ) q
      (newtonExceptionalSection (maximalFace a) a le_rfl))
    (hw : ∀ a b : Fin 29,
      newtonExceptionalLogFraction q (maximalFace a) a le_rfl (w a) =
        newtonExceptionalLogFraction q (maximalFace b) b le_rfl (w b)) :
    ∃! s : (newtonExceptionalLogForms q).val.obj (op ⊤), ∀ a : Fin 29,
      (newtonExceptionalLogForms q).val.map
        (homOfLE (le_top : openFace (maximalFace a) ≤ ⊤)).op s =
        newtonExceptionalLogSection q (maximalFace a) a le_rfl (w a) := by
  let X := witnessNewtonScheme
  let M := newtonExceptionalLogForms q
  let F : TopCat.Sheaf AddCommGrpCat X.toTopCat := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let U := witnessNewtonMaximalOpens
  let v (a : Fin 29) : F.obj.obj (op (U a)) :=
    newtonExceptionalLogSection q (maximalFace a) a le_rfl (w a)
  refine F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) ?_ v ?_
  · intro x _
    rw [witnessNewtonMaximalOpens_cover]
    trivial
  · intro a b
    let S := faceInter (maximalFace a) (maximalFace b)
    let g := (eqToIso (witnessNewtonMaximalOpens_inter a b).symm).hom.op
    have hinj : Function.Injective (F.obj.map g) :=
      (ConcreteCategory.bijective_of_isIso (F.obj.map g)).injective
    apply hinj
    change F.obj.map g (F.obj.map (homOfLE inf_le_left).op (v a)) =
      F.obj.map g (F.obj.map (homOfLE inf_le_right).op (v b))
    have ha : S ≤ maximalFace a := Finset.inter_subset_left
    have hb : S ≤ maximalFace b := Finset.inter_subset_right
    have ga : (homOfLE inf_le_left).op ≫ g = (homOfLE (openFace_le ha)).op :=
      Subsingleton.elim _ _
    have gb : (homOfLE inf_le_right).op ≫ g = (homOfLE (openFace_le hb)).op :=
      Subsingleton.elim _ _
    rw [← F.obj.map_comp_apply, ← F.obj.map_comp_apply, ga, gb]
    exact newtonExceptionalLogSection_overlap_of_fraction_eq q ha hb a b le_rfl le_rfl
      (w a) (w b) (hw a b)

#print axioms newtonExceptionalLogSection_restrict_of_fraction_eq
#print axioms newtonExceptionalLogSection_overlap_of_fraction_eq
#print axioms existsUnique_newtonCartierLogSection_of_fraction_eq
#print axioms newtonExceptionalLogFraction_injective

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
