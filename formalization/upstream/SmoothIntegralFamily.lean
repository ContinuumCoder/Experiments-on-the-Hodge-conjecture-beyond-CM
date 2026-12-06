import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced
import OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Topology.JacobsonSpace

/-! Irreducible fibres over a dense set characterize the required smooth total space. -/

namespace MumfordUpstream

open Set AlgebraicGeometry CategoryTheory

noncomputable section

variable {X S : Scheme.{0}}

/-- For an open scheme map to an irreducible base, irreducibility over a
dense set of base points suffices to make the total space irreducible. -/
theorem irreducibleSpace_of_dense_irreducibleFibres (f : X ⟶ S) (hf : IsOpenMap f)
    [IrreducibleSpace S] (T : Set S) (hT : Dense T)
    (hF : ∀ t ∈ T, IrreducibleSpace (f.fiber t)) : IrreducibleSpace X := by
  have hX : Nonempty X := by
    obtain ⟨t,ht⟩ := hT.nonempty
    let : IrreducibleSpace (f.fiber t) := hF t ht
    obtain ⟨z⟩ := (inferInstance : Nonempty (f.fiber t))
    exact ⟨f.fiberι t z⟩
  refine { toNonempty := hX, toPreirreducibleSpace := .of_forall_nonempty_inter ?_ }
  intro U V hU hV hU' hV'
  have hW : ((f '' U) ∩ (f '' V)).Nonempty :=
    nonempty_preirreducible_inter (hf _ hU) (hf _ hV) (hU'.image _) (hV'.image _)
  obtain ⟨t,⟨htU,htV⟩,htT⟩ := (dense_iff_inter_open.mp hT) _ ((hf _ hU).inter (hf _ hV)) hW
  let : IrreducibleSpace (f.fiber t) := hF t htT
  let u : f.fiber t → X := f.fiberι t
  have hU₀ : (u ⁻¹' U).Nonempty := by
    obtain ⟨x,hx,hxe⟩ := htU
    obtain ⟨z,hz⟩ := (f.range_fiberι t).symm.subset (Set.mem_singleton_iff.mpr hxe)
    refine ⟨z,?_⟩
    change f.fiberι t z ∈ U
    rwa [hz]
  have hV₀ : (u ⁻¹' V).Nonempty := by
    obtain ⟨x,hx,hxe⟩ := htV
    obtain ⟨z,hz⟩ := (f.range_fiberι t).symm.subset (Set.mem_singleton_iff.mpr hxe)
    refine ⟨z,?_⟩
    change f.fiberι t z ∈ V
    rwa [hz]
  obtain ⟨z,hzU,hzV⟩ := nonempty_preirreducible_inter
    (hU.preimage (f.fiberι t).continuous) (hV.preimage (f.fiberι t).continuous) hU₀ hV₀
  exact ⟨u z,hzU,hzV⟩

/-- A smooth family over an irreducible Jacobson base is integral if its
closed fibres are irreducible and its total space is smooth over ℂ. -/
theorem smoothComplexFamily_isIntegral_of_closedFibres {s : S ⟶ Spec (.of ℂ)} (f : X ⟶ S)
    [IrreducibleSpace S] [JacobsonSpace S] [Smooth f] [Smooth s]
    (hFibres : ∀ t ∈ closedPoints S, IrreducibleSpace (f.fiber t)) : IsIntegral X := by
  have hI : IrreducibleSpace X := irreducibleSpace_of_dense_irreducibleFibres f f.isOpenMap _
    (fun t => by rw [closure_closedPoints]; exact mem_univ t) hFibres
  have hR : IsReduced X :=
    @OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced.Construction.isReduced_smooth_over_field
      ℂ _ _ (f ≫ s) inferInstance
  exact (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr ⟨hI,hR⟩

#print axioms smoothComplexFamily_isIntegral_of_closedFibres

end
end MumfordUpstream
