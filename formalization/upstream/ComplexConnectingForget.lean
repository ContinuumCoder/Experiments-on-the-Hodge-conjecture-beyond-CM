import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Complex.Basic

/-! The ordinary connecting on complex cochains after forgetting to abelian groups. -/

namespace MumfordUpstream.ComplexConnectingForget

open CategoryTheory HomologicalComplex Preadditive

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev C := ModuleCat.{0} ℂ
private abbrev A := AddCommGrpCat.{0}
private abbrev U : C ⥤ A := forget₂ C A

local instance connectingSelfForget : HasForget₂ A A := ⟨𝟭 A,rfl⟩
local instance connectingSelfForgetAdditive : (forget₂ A A).Additive :=
  inferInstanceAs ((𝟭 A).Additive)
local instance connectingSelfForgetHomology : (forget₂ A A).PreservesHomology :=
  inferInstanceAs ((𝟭 A).PreservesHomology)

variable {ι : Type} {c : ComplexShape ι}

private abbrev F := U.mapHomologicalComplex c

theorem homologyMapIso_apply_cyclesMk (K : HomologicalComplex C c) (i : ι)
    (x : (U.obj (K.X i))) (j : ι) (hij : c.next i = j)
    (hx : (U.map (K.d i j)) x = 0) :
    ((K.sc i).mapHomologyIso U).hom
      ((F.obj K).homologyπ i ((F.obj K).cyclesMk x j hij hx)) =
    (U.map (K.homologyπ i)) (K.cyclesMk x j hij hx) := by
  let a := (F.obj K).cyclesMk x j hij hx
  let b := K.cyclesMk x j hij hx
  let t := (K.sc i).mapCyclesIso U
  let e := (K.sc i).mapHomologyIso U
  have hc : t.hom a = b := by
    apply (AddCommGrpCat.mono_iff_injective (U.map (K.iCycles i))).mp inferInstance
    have h := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles (K.sc i) U) a
    change (U.map (K.iCycles i)) (t.hom a) = (F.obj K).iCycles i a at h
    exact h.trans (((F.obj K).i_cyclesMk x j hij hx).trans (K.i_cyclesMk x j hij hx).symm)
  let S := K.sc i
  let hl := S.leftHomologyData
  have hh : (S.map U).homologyπ ≫ e.hom = t.hom ≫ U.map S.homologyπ := by
    change (S.map U).homologyπ ≫ (S.mapHomologyIso U).hom = _
    rw [hl.mapHomologyIso_eq U, Iso.trans_hom,
      ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
    change t.hom ≫ U.map hl.π ≫ U.map hl.homologyIso.inv = _
    rw [← U.map_comp]
    congr 2
    change S.leftHomologyπ ≫ S.leftHomologyData.homologyIso.inv = S.homologyπ
    rw [ShortComplex.LeftHomologyData.homologyIso_leftHomologyData]
    rfl
  have h := ConcreteCategory.congr_hom hh a
  simp only [ConcreteCategory.comp_apply] at h
  change e.hom ((F.obj K).homologyπ i a) = (U.map (K.homologyπ i)) (t.hom a) at h
  exact h.trans (congrArg _ hc)

/-- The connecting homomorphism is natural under forgetting scalar
multiplication, with the same cochain lifts on both sides. -/
theorem forgetComplexConnecting (S : ShortComplex (HomologicalComplex C c))
    (hS : S.ShortExact) (hT : (S.map F).ShortExact) (i j : ι) (hij : c.Rel i j) :
    ((S.X₃.sc i).mapHomologyIso U).hom ≫ U.map (hS.δ i j hij) =
      hT.δ i j hij ≫ ((S.X₁.sc j).mapHomologyIso U).hom := by
  let T := S.map F
  let hnext := c.next_eq' hij
  apply (cancel_epi (T.X₃.homologyπ i)).mp
  apply ConcreteCategory.hom_ext
  intro z
  let x := T.X₃.iCycles i z
  have hx : T.X₃.d i j x = 0 := ConcreteCategory.congr_hom (T.X₃.iCycles_d i j) z
  let : Epi T.g := hT.epi_g
  obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective (T.g.f i)).mp inferInstance x
  have hdy : T.g.f j (T.X₂.d i j y) = 0 := by
    have hh := ConcreteCategory.congr_hom (T.g.comm i j).symm y
    change T.g.f j (T.X₂.d i j y) = T.X₃.d i j (T.g.f i y) at hh
    rw [hh,hy,hx]
  let V := HomologicalComplex.eval A c j
  obtain ⟨a,ha⟩ := (ShortComplex.ab_exact_iff (T.map V)).mp (hT.map_of_exact V).exact _ hdy
  change T.f.f j a = T.X₂.d i j y at ha
  let k := c.next j
  have hk : c.next j = k := rfl
  have h₁ : T.X₁.d j k a = 0 := hT.d_eq_zero_of_f_eq_d_apply i j y a ha k
  have h₂ : U.map (S.X₁.d j k) a = 0 := hS.d_eq_zero_of_f_eq_d_apply i j y a ha k
  have hz : T.X₃.cyclesMk x j hnext hx = z := by
    apply (AddCommGrpCat.mono_iff_injective (T.X₃.iCycles i)).mp inferInstance
    exact T.X₃.i_cyclesMk x j hnext hx
  change U.map (hS.δ i j hij) (((S.X₃.sc i).mapHomologyIso U).hom (T.X₃.homologyπ i z)) =
    ((S.X₁.sc j).mapHomologyIso U).hom (hT.δ i j hij (T.X₃.homologyπ i z))
  rw [← hz]
  have hA := hS.δ_apply i j hij x hx y hy a ha k hk
  have hB := hT.δ_apply i j hij x hx y hy a ha k hk
  change hT.δ i j hij (T.X₃.homologyπ i (T.X₃.cyclesMk x j hnext hx)) =
    T.X₁.homologyπ j (T.X₁.cyclesMk a k hk h₁) at hB
  rw [hB]
  change U.map (hS.δ i j hij)
      (((S.X₃.sc i).mapHomologyIso U).hom ((F.obj S.X₃).homologyπ i ((F.obj S.X₃).cyclesMk x j hnext hx))) =
    ((S.X₁.sc j).mapHomologyIso U).hom ((F.obj S.X₁).homologyπ j ((F.obj S.X₁).cyclesMk a k hk h₁))
  rw [homologyMapIso_apply_cyclesMk,homologyMapIso_apply_cyclesMk]
  exact hA

#print axioms forgetComplexConnecting

end
end MumfordUpstream.ComplexConnectingForget
