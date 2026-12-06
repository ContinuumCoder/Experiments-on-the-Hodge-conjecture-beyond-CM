import MumfordUpstream.CanonicalPointIdealPoleTerms
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.LocalDescent

/-! Gluing for the pole test associated to an actual divisor atlas. -/

namespace MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

open CategoryTheory TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.Comparison.Betti
open MumfordUpstream.CubicAmbientTopology (holomorphicOpenRestriction)
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

variable {X : TopCat.{0}} {O : Opens X}
  [ChartedSpace Model X] [IsManifold 𝓘(ℂ, Model) ∞ X]

/-- The actual restriction of a pole form along an inclusion of ambient opens. -/
def restrictPoleSection (A : DivisorAtlas X O) (p k : ℕ) (S : Set X)
    {W V : Opens X} (h : V ≤ W) : poleSubmodule A p k S W →ₗ[ℂ] poleSubmodule A p k S V :=
  (((holomorphicOpenRestriction (inf_le_inf_right O h) p).comp (poleSubmodule A p k S W).subtype).codRestrict
    (poleSubmodule A p k S V) (fun x => PoleTest.restrict A h x.property))

private theorem existsUnique_complementForm_glue (p : ℕ) {ι : Type} (U : ι → Opens X)
    (a : ∀ i, Holomorphic.DeRhamComplex.forms Model (↥(U i ⊓ O)) p)
    (ha : ∀ i j, holomorphicOpenRestriction (U := (U i ⊓ U j) ⊓ O)
        (inf_le_inf_right O inf_le_left) p (a i) =
      holomorphicOpenRestriction (U := (U i ⊓ U j) ⊓ O) (inf_le_inf_right O inf_le_right) p (a j)) :
    ∃! b : Holomorphic.DeRhamComplex.forms Model (↥(iSup U ⊓ O)) p,
      ∀ i, holomorphicOpenRestriction (inf_le_inf_right O (le_iSup U i)) p b = a i := by
  let C : ι → Opens X := fun i => U i ⊓ O
  have hint (i j : ι) : C i ⊓ C j = (U i ⊓ U j) ⊓ O := by
    simp [C, inf_left_comm, inf_comm]
  have hcompat (i j : ι) (V : Opens X) (hV : V = (U i ⊓ U j) ⊓ O)
      (hVi : V ≤ C i) (hVj : V ≤ C j) :
      holomorphicOpenRestriction hVi p (a i) = holomorphicOpenRestriction hVj p (a j) := by
    subst V
    exact ha i j
  have hcover : iSup C = iSup U ⊓ O := by
    ext x
    simp only [C, Opens.coe_iSup, Opens.coe_inf, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩, fun ⟨⟨i, hi⟩, hx⟩ => ⟨i, hi, hx⟩⟩
  have hglue (V : Opens X) (hV : iSup C = V) (h : ∀ i, C i ≤ V) :
      ∃! b : Holomorphic.DeRhamComplex.forms Model V p,
        ∀ i, holomorphicOpenRestriction (h i) p b = a i := by
    subst V
    exact Holomorphic.LocalDescent.existsUnique_holomorphicForm_glue Model X p C a
      (fun i j => hcompat i j _ (hint i j) inf_le_left inf_le_right)
  exact hglue _ hcover (fun i => inf_le_inf_right O (le_iSup U i))

/-- The local numerator test on the complement is a sheaf condition. -/
theorem existsUnique_poleSection_glue (A : DivisorAtlas X O) (p k : ℕ) (S : Set X)
    {ι : Type} (U : ι → Opens X) (a : ∀ i, poleSubmodule A p k S (U i))
    (ha : ∀ i j, restrictPoleSection A p k S (V := U i ⊓ U j) inf_le_left (a i) =
      restrictPoleSection A p k S (V := U i ⊓ U j) inf_le_right (a j)) :
    ∃! b : poleSubmodule A p k S (iSup U),
      ∀ i, restrictPoleSection A p k S (le_iSup U i) b = a i := by
  have hcomp (i j : ι) : holomorphicOpenRestriction (U := (U i ⊓ U j) ⊓ O)
      (inf_le_inf_right O inf_le_left) p (a i).val =
    holomorphicOpenRestriction (U := (U i ⊓ U j) ⊓ O) (inf_le_inf_right O inf_le_right) p (a j).val :=
    congrArg Subtype.val (ha i j)
  obtain ⟨b, hb, hb_unique⟩ := existsUnique_complementForm_glue p U (fun i => (a i).val) hcomp
  have h_b : b ∈ poleSubmodule A p k S (iSup U) := by
    change PoleTest A p k S (iSup U) b
    intro j x hx
    have hx' : A.chart j x ∈ ⋃ i, (U i : Set X) := by
      rw [← Opens.coe_iSup]
      exact hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    obtain ⟨V,hxV,hV,η,hη,hm⟩ := (a i).property j x hi
    have hV' : V ≤ divisorChartPreimage A j (iSup U) := fun y hy => le_iSup U i (hV hy)
    refine ⟨V,hxV,hV',η,?_,hm⟩
    change divisorChartPullback A j (iSup U) V hV' p b = divisorChartPole A j p k V η
    have he := divisorChartPullback_restrict A j p (le_iSup U i) le_rfl hV' hV b
    have hId : holomorphicOpenRestriction (inf_le_inf_right (divisorChartComplement A j) (le_rfl : V ≤ V)) p
        (divisorChartPullback A j (iSup U) V hV' p b) = divisorChartPullback A j (iSup U) V hV' p b :=
      Holomorphic.HolomorphicPullback.pullback_id p _
    rw [hb i,hId] at he
    exact he.symm.trans hη
  refine ⟨⟨b,h_b⟩,fun i => Subtype.ext (hb i),?_⟩
  intro c hc
  apply Subtype.ext
  apply hb_unique
  exact fun i => congrArg Subtype.val (hc i)

/-- The pole presheaf already is a sheaf on the ambient manifold. -/
theorem polePresheaf_isSheaf (A : DivisorAtlas X O) (p k : ℕ) (S : Set X) :
    TopCat.Presheaf.IsSheaf (X := X) (polePresheaf A p k S) := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := X) (polePresheaf A p k S)).mpr
  intro ι U a ha
  exact existsUnique_poleSection_glue A p k S U a ha

#print axioms polePresheaf_isSheaf

end
end MumfordUpstream.ProjectiveHypersurfaceFilteredPoles
