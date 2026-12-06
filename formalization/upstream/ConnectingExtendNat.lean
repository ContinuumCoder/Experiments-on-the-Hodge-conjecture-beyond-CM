import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Extending a nonnegative cochain sequence to integer degrees preserves
the connecting homomorphism, with the usual cochain normalization. -/

namespace MumfordUpstream.ConnectingExtendNat

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev A := AddCommGrpCat.{0}
private abbrev E := ComplexShape.embeddingUpNat
private abbrev F := ComplexShape.Embedding.extendFunctor E A

local instance extendConnectingSelfForget : HasForget₂ A A := ⟨𝟭 A,rfl⟩
local instance extendConnectingSelfForgetAdditive : (forget₂ A A).Additive :=
  inferInstanceAs ((𝟭 A).Additive)
local instance extendConnectingSelfForgetHomology : (forget₂ A A).PreservesHomology :=
  inferInstanceAs ((𝟭 A).PreservesHomology)

private abbrev X (K : CochainComplex A ℕ) (n : ℕ) :=
  K.extendXIso E (i := n) (i' := (n : ℤ)) rfl

private abbrev H (K : CochainComplex A ℕ) (n : ℕ) :=
  K.extendHomologyIso E (j := n) (j' := (n : ℤ)) rfl

/-- Integer extension of an exact sequence of nonnegative cochain complexes. -/
theorem shortExact_extendNat (S : ShortComplex (CochainComplex A ℕ)) (hS : S.ShortExact) :
    (S.map F).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro z
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    let V := HomologicalComplex.eval A (.up ℕ) z
    let W := HomologicalComplex.eval A (.up ℤ) (z:ℤ)
    let t : (S.map F).map W ≅ S.map V := by
      refine ShortComplex.isoMk (X S.X₁ z) (X S.X₂ z) (X S.X₃ z) ?_ ?_
      · change (X S.X₁ z).hom ≫ S.f.f z = (extendMap S.f E).f (z:ℤ) ≫ (X S.X₂ z).hom
        erw [extendMap_f S.f E (i := z) (i' := (z:ℤ)) rfl]
        change (X S.X₁ z).hom ≫ S.f.f z = ((X S.X₁ z).hom ≫ S.f.f z ≫ (X S.X₂ z).inv) ≫ (X S.X₂ z).hom
        simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
      · change (X S.X₂ z).hom ≫ S.g.f z = (extendMap S.g E).f (z:ℤ) ≫ (X S.X₃ z).hom
        erw [extendMap_f S.g E (i := z) (i' := (z:ℤ)) rfl]
        change (X S.X₂ z).hom ≫ S.g.f z = ((X S.X₂ z).hom ≫ S.g.f z ≫ (X S.X₃ z).inv) ≫ (X S.X₃ z).hom
        simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact ShortComplex.shortExact_of_iso t.symm ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS z)
  · have h (n : ℕ) : E.f n ≠ z := fun hn => hz (hn ▸ Int.natCast_nonneg n)
    let T := (S.map F).map (HomologicalComplex.eval A (.up ℤ) z)
    have h₁ : IsZero T.X₁ := S.X₁.isZero_extend_X E z h
    have h₂ : IsZero T.X₂ := S.X₂.isZero_extend_X E z h
    have h₃ : IsZero T.X₃ := S.X₃.isZero_extend_X E z h
    exact ShortComplex.Splitting.shortExact
      { r := 0, s := 0, f_r := h₁.eq_of_src _ _, s_g := h₃.eq_of_tgt _ _, id := h₂.eq_of_src _ _ }

private theorem map_apply {K L : CochainComplex A ℕ} (f : K ⟶ L) (n : ℕ) (x : K.X n) :
    (HomologicalComplex.extendMap f E).f (n : ℤ) ((X K n).inv x) = (X L n).inv (f.f n x) := by
  erw [HomologicalComplex.extendMap_f f E (i := n) (i' := (n:ℤ)) rfl]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

private theorem differential_apply (K : CochainComplex A ℕ) (i j : ℕ) (x : K.X i) :
    (K.extend E).d (i : ℤ) (j : ℤ) ((X K i).inv x) = (X K j).inv (K.d i j x) := by
  erw [K.extend_d_eq E (i := i) (j := j) (i' := (i:ℤ)) (j' := (j:ℤ)) rfl rfl]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

private theorem cycle_apply (K : CochainComplex A ℕ) (j : ℕ) (x : K.X j)
    (hx : K.d j (j+1) x = 0) :
    let a := (K.extend E).cyclesMk ((X K j).inv x) ((j:ℤ)+1)
      ((ComplexShape.up ℤ).next_eq' (by rfl)) (by
        change (K.extend E).d (j:ℤ) ((j+1 : ℕ):ℤ) ((X K j).inv x) = 0
        rw [differential_apply,hx,map_zero])
    (H K j).hom ((K.extend E).homologyπ (j:ℤ) a) =
      K.homologyπ j (K.cyclesMk x (j+1) ((ComplexShape.up ℕ).next_eq' (by rfl)) hx) := by
  intro a
  let b := K.cyclesMk x (j+1) ((ComplexShape.up ℕ).next_eq' (by rfl)) hx
  let t := K.extendCyclesIso E (j := j) (j' := (j : ℤ)) rfl
  have h : t.hom a = b := by
    apply (AddCommGrpCat.mono_iff_injective (K.iCycles j)).mp inferInstance
    have h₁ := ConcreteCategory.congr_hom (K.extendCyclesIso_hom_iCycles E (j := j) (j' := (j:ℤ)) rfl) a
    change K.iCycles j (t.hom a) = (X K j).hom ((K.extend E).iCycles (j:ℤ) a) at h₁
    have hA : (K.extend E).iCycles (j:ℤ) a = (X K j).inv x :=
      (K.extend E).i_cyclesMk _ _ _ _
    have hB : K.iCycles j b = x := K.i_cyclesMk _ _ _ _
    exact h₁.trans ((congrArg (X K j).hom hA).trans ((Iso.inv_hom_id_apply (X K j) x).trans hB.symm))
  have h₂ := ConcreteCategory.congr_hom (K.homologyπ_extendHomologyIso_hom E (j := j) (j' := (j:ℤ)) rfl) a
  change (H K j).hom ((K.extend E).homologyπ (j:ℤ) a) = K.homologyπ j (t.hom a) at h₂
  exact h₂.trans (congrArg _ h)

/-- The connecting in the integer complex agrees with the connecting
in the original nonnegative sequence of cochains. -/
theorem connecting_extendNat (S : ShortComplex (CochainComplex A ℕ)) (hS : S.ShortExact)
    (hT : (S.map F).ShortExact) (n : ℕ) :
    hT.δ (n:ℤ) ((n:ℤ)+1) rfl ≫ (H S.X₁ (n+1)).hom =
      (H S.X₃ n).hom ≫ hS.δ n (n+1) rfl := by
  let T := S.map F
  let u := (S.X₃.extendCyclesIso E (j := n) (j' := (n : ℤ)) rfl).inv ≫ T.X₃.homologyπ (n:ℤ)
  apply (cancel_epi u).mp
  apply ConcreteCategory.hom_ext
  intro z
  let x := S.X₃.iCycles n z
  have hx : S.X₃.d n (n+1) x = 0 := ConcreteCategory.congr_hom (S.X₃.iCycles_d n (n+1)) z
  let : Epi S.g := hS.epi_g
  obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective (S.g.f n)).mp inferInstance x
  have hdy : S.g.f (n+1) (S.X₂.d n (n+1) y) = 0 := by
    have hh := ConcreteCategory.congr_hom (S.g.comm n (n+1)).symm y
    change S.g.f (n+1) (S.X₂.d n (n+1) y) = S.X₃.d n (n+1) (S.g.f n y) at hh
    rw [hh,hy,hx]
  let V := HomologicalComplex.eval A (.up ℕ) (n+1)
  obtain ⟨a,ha⟩ := (ShortComplex.ab_exact_iff (S.map V)).mp (hS.map_of_exact V).exact _ hdy
  change S.f.f (n+1) a = S.X₂.d n (n+1) y at ha
  have hn : (ComplexShape.up ℕ).next (n+1) = n+2 := (ComplexShape.up ℕ).next_eq' rfl
  have hn' : (ComplexShape.up ℤ).next ((n:ℤ)+1) = (n:ℤ)+2 :=
    (ComplexShape.up ℤ).next_eq' (by change (n:ℤ)+1+1=(n:ℤ)+2; omega)
  have h₀ : S.X₁.d (n+1) (n+2) a = 0 := hS.d_eq_zero_of_f_eq_d_apply n (n+1) y a ha _
  let x' := (X S.X₃ n).inv x
  let y' := (X S.X₂ n).inv y
  let a' := (X S.X₁ (n+1)).inv a
  have hx' : T.X₃.d (n:ℤ) ((n:ℤ)+1) x' = 0 := by
    change (S.X₃.extend E).d (n:ℤ) ((n+1 : ℕ):ℤ) ((X S.X₃ n).inv x) = 0
    rw [differential_apply,hx,map_zero]
  have hy' : T.g.f (n:ℤ) y' = x' := by
    change (HomologicalComplex.extendMap S.g E).f (n:ℤ) ((X S.X₂ n).inv y) = _
    rw [map_apply,hy]
  have ha' : T.f.f ((n:ℤ)+1) a' = T.X₂.d (n:ℤ) ((n:ℤ)+1) y' := by
    change (HomologicalComplex.extendMap S.f E).f ((n+1 : ℕ):ℤ) ((X S.X₁ (n+1)).inv a) =
      (S.X₂.extend E).d (n:ℤ) ((n+1 : ℕ):ℤ) ((X S.X₂ n).inv y)
    rw [map_apply,differential_apply,ha]
  let z' := T.X₃.cyclesMk x' ((n:ℤ)+1) ((ComplexShape.up ℤ).next_eq' rfl) hx'
  have hz : (S.X₃.extendCyclesIso E (j := n) (j' := (n : ℤ)) rfl).inv z = z' := by
    apply (AddCommGrpCat.mono_iff_injective (T.X₃.iCycles (n:ℤ))).mp inferInstance
    have h := ConcreteCategory.congr_hom (S.X₃.extendCyclesIso_inv_iCycles E (j := n) (j' := (n:ℤ)) rfl) z
    change _ = x' at h
    exact h.trans (T.X₃.i_cyclesMk x' _ _ hx').symm
  have hA := hS.δ_apply n (n+1) rfl x hx y hy a ha (n+2) hn
  have hB := hT.δ_apply (n:ℤ) ((n:ℤ)+1) rfl x' hx' y' hy' a' ha' ((n:ℤ)+2) hn'
  change (H S.X₁ (n+1)).hom (hT.δ (n:ℤ) ((n:ℤ)+1) rfl (u z)) =
    hS.δ n (n+1) rfl ((H S.X₃ n).hom (u z))
  have hu : u z = T.X₃.homologyπ (n:ℤ) z' := by
    exact congrArg (T.X₃.homologyπ (n:ℤ)) hz
  rw [hu]
  change hT.δ (n:ℤ) ((n:ℤ)+1) rfl (T.X₃.homologyπ (n:ℤ) z') = _ at hB
  rw [hB]
  exact (cycle_apply S.X₁ (n+1) a h₀).trans
    (hA.symm.trans (congrArg (hS.δ n (n+1) rfl) (cycle_apply S.X₃ n x hx).symm))

#print axioms connecting_extendNat
#print axioms shortExact_extendNat

end
end MumfordUpstream.ConnectingExtendNat
