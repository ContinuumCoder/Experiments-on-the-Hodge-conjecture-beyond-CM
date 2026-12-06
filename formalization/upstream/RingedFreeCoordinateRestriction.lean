import MumfordUpstream.RingedFreeSectionGenerators

/-! Coordinates of a finite free module commute with the literal
restriction on sections. -/

namespace MumfordUpstream.RingedFreeSectionGenerators

open CategoryTheory TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {X : TopCat.{0}} (R : TopCat.Sheaf RingCat.{0} X)

theorem ringedFreeSectionsCoordinates_restrict {I : Type} [Fintype I] [DecidableEq I]
    {U V : Opens X} (h : V ≤ U) (s : (SheafOfModules.free (R := R) I).val.obj (op U)) (i : I) :
    ringedFreeSectionsCoordinates R V I ((SheafOfModules.free (R := R) I).val.map (homOfLE h).op s) i =
      R.obj.map (homOfLE h).op (ringedFreeSectionsCoordinates R U I s i) := by
  let r := (homOfLE h).op
  let M := SheafOfModules.free (R := R) I
  let c := ringedFreeSectionsCoordinates R U I s
  let e := ringedFreeSectionsCoordinates R V I
  let gen (W : Opens X) (j : I) : M.val.obj (op W) := (SheafOfModules.freeSection (R := R) j).val (op W)
  have hU : ∑ j : I, c j • gen U j = s := ringedFreeSections_sum_generators R U s
  have hs : M.val.map r s = ∑ j : I, R.obj.map r (c j) • gen V j := by
    have hEq := congrArg (M.val.map r) hU.symm
    refine hEq.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hn : M.val.map r (gen U j) = gen V j := (SheafOfModules.freeSection (R := R) j).property r
    have hr := (M.val.restrictₛₗ r).map_smulₛₗ (c j) (gen U j)
    exact hr.trans (congrArg (R.obj.map r (c j) • ·) hn)
  change e (M.val.map r s) i = R.obj.map r (c i)
  rw [hs,map_sum]
  have hTerm (j : I) : e (R.obj.map r (c j) • gen V j) = (R.obj.map r (c j)) • Pi.single j 1 :=
    (e.map_smul _ _).trans (congrArg (R.obj.map r (c j) • ·)
      (ringedFreeSectionsCoordinates_generator R V j))
  rw [Finset.sum_congr rfl (fun j _ => hTerm j)]
  simp [Finset.sum_apply,Pi.single_apply]

theorem ringedFreeSections_restrict_injective_of_scalars {I : Type} [Fintype I] [DecidableEq I]
    {U V : Opens X} (h : V ≤ U) (hr : Function.Injective (R.obj.map (homOfLE h).op)) :
    Function.Injective ((SheafOfModules.free (R := R) I).val.map (homOfLE h).op) := by
  intro a b hEq
  apply (ringedFreeSectionsCoordinates R U I).injective
  funext i
  apply hr
  exact (ringedFreeSectionsCoordinates_restrict R h a i).symm.trans
    ((congrArg (fun s => ringedFreeSectionsCoordinates R V I s i) hEq).trans
      (ringedFreeSectionsCoordinates_restrict R h b i))

#print axioms ringedFreeSections_restrict_injective_of_scalars

end
end MumfordUpstream.RingedFreeSectionGenerators
