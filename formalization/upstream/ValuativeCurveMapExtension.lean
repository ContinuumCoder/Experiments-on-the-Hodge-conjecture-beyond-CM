import MumfordUpstream.ProperRationalMapValuationStalk

/-! A morphism from a dense open of an integral scheme with valuation
stalks extends to a proper target over the same base. -/

namespace MumfordUpstream.ValuativeCurveMapExtension

open AlgebraicGeometry CategoryTheory Limits Set
open ProperRationalMapValuationStalk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem exists_morphism_extending_open {S X Y : Scheme}
    (s : X ⟶ S) (t : Y ⟶ S) [IsIntegral X] [Y.IsSeparated] [S.IsSeparated] [IsProper t]
    (hVal : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (U : X.Opens) (hU : Dense (U : Set X)) (f : U.toScheme ⟶ Y)
    (hf : f ≫ t = U.ι ≫ s) :
    ∃ g : X ⟶ Y, U.ι ≫ g = f ∧ g ≫ t = s := by
  let p : X.PartialMap Y := ⟨U,hU,f⟩
  let r := p.toRationalMap
  have hfη : r.fromFunctionField ≫ t = X.fromSpecStalk (genericPoint X) ≫ s := by
    have hη : genericPoint X ∈ U := by
      obtain ⟨x,hx⟩ := hU.nonempty
      exact (genericPoint_specializes x).mem_open U.isOpen hx
    change (U.fromSpecStalkOfMem (genericPoint X) hη ≫ f) ≫ t = _
    rw [Category.assoc, hf, ← Category.assoc, U.fromSpecStalkOfMem_ι]
  have hDom : r.domain = ⊤ := by
    apply top_unique
    intro x _
    let _ := hVal x
    exact mem_rationalDomain_of_valuationStalk s t r hfη x
  let _ : IsIso r.domain.ι := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [Scheme.Opens.opensRange_ι, hDom]
  let g := inv r.domain.ι ≫ r.toPartialMap.hom
  have hComp : U.ι ≫ inv r.domain.ι = X.homOfLE p.le_domain_toRationalMap := by
    apply (cancel_mono r.domain.ι).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, X.homOfLE_ι]
  have hg : U.ι ≫ g = f := by
    rw [← Category.assoc, hComp]
    exact p.toPartialMap_toRationalMap_restrict
  refine ⟨g, hg, ?_⟩
  let _ : IsDominant U.ι := ⟨by
    change Dense (range U.ι)
    rwa [Scheme.Opens.range_ι]⟩
  let _ : IsSeparated (terminal.from S) := by
    rw [← Scheme.isSeparated_iff]
    infer_instance
  apply ext_of_isDominant_of_isSeparated (terminal.from S) (Subsingleton.elim _ _) U.ι
  rw [← Category.assoc, hg, hf]

#print axioms exists_morphism_extending_open

end

end MumfordUpstream.ValuativeCurveMapExtension
