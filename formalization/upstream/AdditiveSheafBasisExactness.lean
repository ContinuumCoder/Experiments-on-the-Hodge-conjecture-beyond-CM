import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! An exact sequence of sheaves of abelian groups can be checked on
a basis on which the sequence of sections is short exact. -/

namespace MumfordUpstream.AdditiveSheafBasisExactness

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : TopCat.{0}} {ι : Type*} (W : ι → Opens X) (hW : Opens.IsBasis (Set.range W))

private abbrev Sh (X : TopCat.{0}) := X.Sheaf AddCommGrpCat.{0}
private abbrev app {P Q : Sh X} (f : P ⟶ Q) (U : Opens X) := f.hom.app (op U)

include hW

private theorem mono_of_basisInjective {P Q : Sh X} (f : P ⟶ Q)
    (hf : ∀ j, Function.Injective (app f (W j))) : Mono f := by
  constructor
  intro V a b h
  apply InducedCategory.hom_ext
  apply TopCat.Sheaf.hom_ext V.obj P hW
  intro j
  apply ConcreteCategory.hom_ext
  intro x
  exact hf j (congrArg (fun k => app k (W j) x) h)

private theorem epi_of_basisSurjective {P Q : Sh X} (f : P ⟶ Q)
    (hf : ∀ j, Function.Surjective (app f (W j))) : Epi f := by
  constructor
  intro V a b h
  apply InducedCategory.hom_ext
  apply TopCat.Sheaf.hom_ext Q.obj V hW
  intro j
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y,rfl⟩ := hf j x
  exact congrArg (fun k => app k (W j) y) h

theorem shortExact_of_basisSections (S : ShortComplex (Sh X))
    (hi : ∀ j, Function.Injective (app S.f (W j)))
    (he : ∀ j, Function.Exact (app S.f (W j)) (app S.g (W j)))
    (hs : ∀ j, Function.Surjective (app S.g (W j))) : S.ShortExact := by
  refine { exact := S.exact_iff_epi_kernel_lift.mpr ?_
           mono_f := mono_of_basisInjective W hW S.f hi
           epi_g := epi_of_basisSurjective W hW S.g hs }
  let l := kernel.lift S.g S.f S.zero
  apply epi_of_basisSurjective W hW l
  intro j v
  let k := kernel.ι S.g
  have hk : Mono k.hom := inferInstance
  have hk' : Mono (app k (W j)) := (NatTrans.mono_iff_mono_app k.hom).mp hk (op (W j))
  have hInj : Function.Injective (app k (W j)) :=
    (ConcreteCategory.mono_iff_injective_of_preservesPullback (app k (W j))).mp hk'
  have hz : app S.g (W j) (app k (W j) v) = 0 :=
    congrArg (fun m => app m (W j) v) (kernel.condition S.g)
  obtain ⟨w,hw⟩ := (he j (app k (W j) v)).mp hz
  refine ⟨w,hInj ?_⟩
  exact (congrArg (fun m => app m (W j) w) (kernel.lift_ι S.g S.f S.zero)).trans hw

#print axioms shortExact_of_basisSections

end
end MumfordUpstream.AdditiveSheafBasisExactness
