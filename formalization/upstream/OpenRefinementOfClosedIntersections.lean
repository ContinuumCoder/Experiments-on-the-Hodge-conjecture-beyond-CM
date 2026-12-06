import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Refining the terms of a finite closed intersection by open pieces. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory TopologicalSpace Set

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def idealSubschemeInclusion {X : Scheme} {I J : X.IdealSheafData} (h : J ≤ I) :
    I.subscheme ⟶ J.subscheme :=
  I.subschemeMap J (𝟙 X) (by rw [Scheme.IdealSheafData.map_id]; exact h)

theorem idealSubschemeInclusion_over {X : Scheme} {I J : X.IdealSheafData} (h : J ≤ I) :
    idealSubschemeInclusion h ≫ J.subschemeι = I.subschemeι := by
  rw [idealSubschemeInclusion,Scheme.IdealSheafData.subschemeMap_subschemeι,Category.comp_id]

private theorem inclusion_comp {X : Scheme} {I J K : X.IdealSheafData}
    (h : J ≤ I) (k : K ≤ J) :
    idealSubschemeInclusion h ≫ idealSubschemeInclusion k = idealSubschemeInclusion (k.trans h) := by
  apply (cancel_mono K.subschemeι).1
  rw [Category.assoc,idealSubschemeInclusion_over,idealSubschemeInclusion_over,idealSubschemeInclusion_over]

private theorem isOpenImmersion_of_open_factor {X Y V : Scheme}
    (a : X ⟶ V) [IsClosedImmersion a] (b : Y ⟶ V) [Mono b]
    (f : X ⟶ Y) (hf : f ≫ b = a) (O : Y.Opens) (hRange : range f ⊆ range O.ι)
    (hk : a.ker ≤ (O.ι ≫ b).ker) : IsOpenImmersion f := by
  let u := IsOpenImmersion.lift O.ι f hRange
  have hu : u ≫ O.ι = f := IsOpenImmersion.lift_fac _ _ _
  let w := IsClosedImmersion.lift a (O.ι ≫ b) hk
  have hw : w ≫ a = O.ι ≫ b := IsClosedImmersion.lift_fac _ _ _
  have he : u ≫ w = 𝟙 _ := by
    apply (cancel_mono a).1
    rw [Category.assoc,hw,← Category.assoc,hu,hf,Category.id_comp]
  have hwf : w ≫ f = O.ι := by
    apply (cancel_mono b).1
    rw [Category.assoc,hf,hw]
  have he' : w ≫ u = 𝟙 _ := by
    apply (cancel_mono O.ι).1
    rw [Category.assoc,hu,hwf,Category.id_comp]
  let e : X ≅ O.toScheme := ⟨u,w,he,he'⟩
  let : IsIso u := e.isIso_hom
  rw [← hu]
  infer_instance

private theorem refinement_open_aux {X : Scheme} {ι : Type} [Finite ι]
    (D E : ι → X.IdealSheafData) (h : ∀ i, D i ≤ E i)
    (hOpen : ∀ i, IsOpenImmersion (idealSubschemeInclusion (h i)))
    (I J : X.IdealSheafData) (hIJ : I ≤ J) (hD : ∀ i, D i ≤ I) (hE : ∀ i, E i ≤ J)
    (hJ : ∀ K : X.IdealSheafData, (∀ i, E i ≤ K) → J ≤ K) :
    IsOpenImmersion (idealSubschemeInclusion hIJ) := by
  let f := idealSubschemeInclusion hIJ
  let q (i : ι) := idealSubschemeInclusion (hD i)
  let r (i : ι) := idealSubschemeInclusion (hE i)
  let b (i : ι) := idealSubschemeInclusion (h i)
  let : ∀ i, IsOpenImmersion (b i) := hOpen
  let V (i : ι) : I.subscheme.Opens := q i ⁻¹ᵁ (b i).opensRange
  let O : I.subscheme.Opens := ⟨⋂ i, (V i : Set I.subscheme),isOpen_iInter_of_finite (fun i => (V i).isOpen)⟩
  have hFactor (i : ι) : f ≫ q i = r i ≫ b i := by
    dsimp only [f,q,r,b]
    rw [inclusion_comp,inclusion_comp]
  have hf : range f ⊆ range O.ι := by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι]
    apply mem_iInter.mpr
    intro i
    exact ⟨r i z,(congrArg (fun g : J.subscheme ⟶ (D i).subscheme => g z) (hFactor i)).symm⟩
  have hLift (i : ι) : range (O.ι ≫ q i) ⊆ range (b i) := by
    rintro x ⟨z,rfl⟩
    exact (mem_iInter.mp z.2) i
  let l (i : ι) := IsOpenImmersion.lift (b i) (O.ι ≫ q i) (hLift i)
  have hl (i : ι) : l i ≫ (E i).subschemeι = O.ι ≫ I.subschemeι := by
    rw [← idealSubschemeInclusion_over (h i),← Category.assoc]
    change (l i ≫ b i) ≫ (D i).subschemeι = _
    rw [IsOpenImmersion.lift_fac,Category.assoc,idealSubschemeInclusion_over]
  have hk : J.subschemeι.ker ≤ (O.ι ≫ I.subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine hJ _ fun i => ?_
    ·
      rw [← hl i]
      exact (le_of_eq (E i).ker_subschemeι.symm).trans ((l i).le_ker_comp (E i).subschemeι)
  exact isOpenImmersion_of_open_factor J.subschemeι I.subschemeι f (idealSubschemeInclusion_over _) O hf hk

/-- The intersection of finitely many chosen open and closed pieces is
open in the intersection of the ambient closed subschemes. -/
theorem iSup_refinement_isOpenImmersion {X : Scheme} {ι : Type} [Finite ι]
    (D E : ι → X.IdealSheafData) (h : ∀ i, D i ≤ E i)
    (hOpen : ∀ i, IsOpenImmersion (idealSubschemeInclusion (h i))) :
    IsOpenImmersion (idealSubschemeInclusion (iSup_mono h)) :=
  refinement_open_aux D E h hOpen _ _ (iSup_mono h) (le_iSup D) (le_iSup E) (fun _ => iSup_le)

#print axioms iSup_refinement_isOpenImmersion

end
end MumfordUpstream
