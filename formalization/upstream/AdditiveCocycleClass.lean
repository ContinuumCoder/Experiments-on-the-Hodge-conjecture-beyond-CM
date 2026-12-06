import MumfordUpstream.OpenHolomorphicInjectiveCohomology
import MumfordUpstream.DerivedExactCochainReadout

/-! Comparison of the class of an explicit additive section cocycle
with the ordinary class of its holomorphic representative. -/

namespace MumfordUpstream.AdditiveCocycleClass

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.DerivedExactCochainReadout

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev A := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev F : C ⥤ A := forget₂ _ _
private abbrev G := F.mapHomologicalComplex (.up ℕ)
local instance : HasDerivedCategory C := HasDerivedCategory.standard _
local instance : HasDerivedCategory A := HasDerivedCategory.standard _

private def generator (V : A) (a : V) : AddCommGrpCat.of ℤ ⟶ V :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun k : ℤ => k • a) (fun i j => add_zsmul a i j))

variable (K : CochainComplex A ℕ) (n : ℕ)

def additiveCocycle (a : K.X n) (ha : K.d n (n+1) a = 0) : K.cycles n :=
  (K.liftCycles (generator _ a) (n+1) (by simp) (by
    apply ConcreteCategory.hom_ext
    intro k
    change K.d n (n+1) (k • a) = 0
    rw [map_zsmul,ha,zsmul_zero])) (1 : ℤ)

theorem additiveCocycle_value (a : K.X n) (ha : K.d n (n+1) a = 0) :
    K.iCycles n (additiveCocycle K n a ha) = a := by
  unfold additiveCocycle
  rw [← ConcreteCategory.comp_apply,liftCycles_i]
  exact one_zsmul a

def additiveCohomologyClass (a : K.X n) (ha : K.d n (n+1) a = 0) : K.homology n :=
  K.homologyπ n (additiveCocycle K n a ha)

variable {K} {L : CochainComplex A ℕ} (u : K ⟶ L)

theorem additiveCohomologyClass_natural (a : K.X n) (ha : K.d n (n+1) a = 0) :
    homologyMap u n (additiveCohomologyClass K n a ha) =
      additiveCohomologyClass L n (u.f n a) (by
        rw [← ConcreteCategory.comp_apply,u.comm,ConcreteCategory.comp_apply,ha,map_zero]) := by
  unfold additiveCohomologyClass
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]
  apply congrArg (L.homologyπ n)
  apply (AddCommGrpCat.mono_iff_injective (L.iCycles n)).mp inferInstance
  rw [← ConcreteCategory.comp_apply,cyclesMap_i,ConcreteCategory.comp_apply,
    additiveCocycle_value,additiveCocycle_value]

variable (M : CochainComplex C ℕ)

theorem additiveCohomologyClass_forget (z : Representatives.cochainCocycles M n) :
    additiveCohomologyClass (G.obj M) n z.val
      ((Representatives.mem_cochainCocycles_iff M n z.val).mp z.property) =
      ((M.sc n).mapHomologyIso F).inv (Representatives.cochainClass M n z) := by
  let a := (M.sc n).moduleCatCyclesIso.inv z
  let e := (M.sc n).mapCyclesIso F
  have ha : (G.obj M).iCycles n (e.inv a) = z.val := by
    exact (ConcreteCategory.congr_hom (mapCyclesIso_inv_iCycles F (M.sc n)) a).trans
      (ConcreteCategory.congr_hom ((M.sc n).moduleCatCyclesIso_inv_iCycles) z)
  have h : additiveCocycle (G.obj M) n z.val
      ((Representatives.mem_cochainCocycles_iff M n z.val).mp z.property) = e.inv a :=
    (AddCommGrpCat.mono_iff_injective ((G.obj M).iCycles n)).mp inferInstance
      ((additiveCocycle_value _ n _ _).trans ha.symm)
  rw [additiveCohomologyClass,h,Representatives.cochainClass_eq_homologyπ M n z]
  exact ConcreteCategory.congr_hom (mapCyclesIso_inv_homologyπ F (M.sc n)) a

#print axioms additiveCohomologyClass_natural
#print axioms additiveCohomologyClass_forget

end
end MumfordUpstream.AdditiveCocycleClass
