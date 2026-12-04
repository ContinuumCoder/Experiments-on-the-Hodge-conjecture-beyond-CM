import MumfordUpstream.CubicAmbientPoleSheaf
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.LocalDescent

/-! # Gluing the local numerator condition on the compact ambient space -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def sectionAfterRestrict {W W' : Opens CompactAmbient} (h : W' ≤ W) (p : ℕ)
    (a : HolomorphicFormsOnAmbientComplementOpen W p) : HolomorphicFormsOnAmbientComplementOpen W' p :=
  holomorphicOpenRestriction (inf_le_inf_right ambientComplement h) p a

/-- Gluing complement forms over a cover of the ambient domain. -/
private theorem existsUnique_complementForm_glue (p : ℕ) {ι : Type} (U : ι → Opens CompactAmbient)
    (a : ∀ i, HolomorphicFormsOnAmbientComplementOpen (U i) p)
    (ha : ∀ i j, sectionAfterRestrict (W' := U i ⊓ U j) inf_le_left p (a i) =
      sectionAfterRestrict (W' := U i ⊓ U j) inf_le_right p (a j)) :
    ∃! b : HolomorphicFormsOnAmbientComplementOpen (iSup U) p,
      ∀ i, sectionAfterRestrict (le_iSup U i) p b = a i := by
  let C : ι → Opens CompactAmbient := fun i => U i ⊓ ambientComplement
  have hint (i j : ι) : C i ⊓ C j = (U i ⊓ U j) ⊓ ambientComplement := by
    simp [C, inf_left_comm, inf_comm]
  have hcompat (i j : ι) (V : Opens CompactAmbient) (hV : V = (U i ⊓ U j) ⊓ ambientComplement)
      (hVi : V ≤ C i) (hVj : V ≤ C j) :
      holomorphicOpenRestriction hVi p (a i) = holomorphicOpenRestriction hVj p (a j) := by
    subst V
    exact ha i j
  have hcover : iSup C = iSup U ⊓ ambientComplement := by
    ext x
    simp only [C, Opens.coe_iSup, Opens.coe_inf, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩, fun ⟨⟨i, hi⟩, hx⟩ => ⟨i, hi, hx⟩⟩
  have hglue (V : Opens CompactAmbient) (hV : iSup C = V) (h : ∀ i, C i ≤ V) :
      ∃! b : Holomorphic.DeRhamComplex.forms AmbientModel V p,
        ∀ i, holomorphicOpenRestriction (h i) p b = a i := by
    subst V
    exact Holomorphic.LocalDescent.existsUnique_holomorphicForm_glue AmbientModel CompactAmbient p C a
      (fun i j => hcompat i j _ (hint i j) inf_le_left inf_le_right)
  exact hglue _ hcover (fun i => inf_le_inf_right ambientComplement (le_iSup U i))

set_option maxHeartbeats 1700000 in
/-- Local representability by pole numerators is itself a sheaf condition. -/
theorem ambientPolePresheaf_isSheaf (p k : ℕ) (S : Set CompactAmbient) :
    TopCat.Presheaf.IsSheaf (X := ambientTop) (ambientPolePresheaf p k S) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := ambientTop) (ambientPolePresheaf p k S)).mpr
  intro ι U a ha
  have hcomp (i j : ι) : sectionAfterRestrict (W' := U i ⊓ U j) inf_le_left p (a i).val =
      sectionAfterRestrict (W' := U i ⊓ U j) inf_le_right p (a j).val :=
    congrArg Subtype.val (ha i j)
  obtain ⟨b, hb, hb_unique⟩ := existsUnique_complementForm_glue p U (fun i => (a i).val) hcomp
  have h_b : b ∈ ambientPoleFormsOnOpen p k S (iSup U) := by
    intro j x hx
    have hx' : ambientChartParametrization j x ∈ ⋃ i, (U i : Set CompactAmbient) := by
      rw [← Opens.coe_iSup]
      exact hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    obtain ⟨r⟩ := (a i).property j x hi
    have hr : r.domain ≤ chartPreimageOpen j (iSup U) := fun y hy => le_iSup U i (r.le_preimage hy)
    refine ⟨⟨r.domain, r.point_mem, hr, r.numerator, ?_⟩⟩
    have he := ambientPoleChartPullback_restrict j p (le_iSup U i) le_rfl hr r.le_preimage b
    change ambientPoleChartPullback j p (U i) r.domain r.le_preimage (sectionAfterRestrict (le_iSup U i) p b) =
      holomorphicOpenRestriction (inf_le_inf_right (affineComplement j) le_rfl) p
        (ambientPoleChartPullback j p (iSup U) r.domain hr b) at he
    have hself : holomorphicOpenRestriction (le_refl (r.domain ⊓ affineComplement j)) p
        (ambientPoleChartPullback j p (iSup U) r.domain hr b) =
        ambientPoleChartPullback j p (iSup U) r.domain hr b :=
      Holomorphic.HolomorphicPullback.pullback_id p _
    have hl := congrArg (ambientPoleChartPullback j p (U i) r.domain r.le_preimage) (hb i)
    exact hself.symm.trans (he.symm.trans (hl.trans r.pullback_eq))
  refine ⟨⟨b, h_b⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    exact hb i
  · intro c hc
    apply Subtype.ext
    apply hb_unique
    intro i
    exact congrArg Subtype.val (hc i)

/-- Sections of the pole sheaf are the actual complement forms satisfying the local condition. -/
def ambientPoleUnderlyingIso (p k : ℕ) (S : Set CompactAmbient) :
    ambientPolePresheaf p k S ≅ (ambientPoleForms p k S).obj := by
  haveI := isIso_toSheafify (Opens.grothendieckTopology CompactAmbient) (ambientPolePresheaf_isSheaf p k S)
  exact asIso (toSheafify (Opens.grothendieckTopology CompactAmbient) (ambientPolePresheaf p k S))

#print axioms ambientPolePresheaf_isSheaf
#print axioms ambientPoleUnderlyingIso

end

end MumfordUpstream.CubicAmbientTopology
