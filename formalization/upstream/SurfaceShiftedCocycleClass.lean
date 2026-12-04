import MumfordUpstream.SurfaceCochainShift
import OAI.AlgebraicTopology.Cohomology.Singular.Representatives
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! # The degree-four shifted map sends each actual cocycle to its class -/

namespace MumfordUpstream.SurfaceShiftedCocycleClass

open CategoryTheory Limits HomologicalComplex ComplexShape
open MumfordUpstream.SurfaceCochainShift
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev E := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)

private def valueMap {M : R} (a : M) : Q ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M a)

private theorem valueMap_apply_one {M : R} (a : M) : valueMap a 1 = a := one_smul ℚ a

private theorem valueMap_comp {M N : R} (a : M) (f : M ⟶ N) : valueMap a ≫ f = valueMap (f a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  exact f.hom.map_smul q a

private theorem extendXIso_transport (L : CochainComplex R ℕ) {n : ℕ} {i j : ℤ}
    (h : i = j) (hi : E.f n = i) (hj : E.f n = j) :
    ((L.extend E).XIsoOfEq h).hom ≫ (L.extendXIso E hj).hom = (L.extendXIso E hi).hom := by
  subst j
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

private theorem extend_liftCocycle {L : CochainComplex R ℕ} {n : ℕ}
    (a : cochainCocycles L n) {j j' : ℤ} (h₀ : E.f n = j) (h₁ : (up ℤ).next j = j')
    (hP : valueMap a.val ≫ (L.extendXIso E h₀).inv ≫ (L.extend E).d j j' = 0) :
    (L.extend E).liftCycles (valueMap a.val ≫ (L.extendXIso E h₀).inv) j' h₁ hP ≫
      (L.extendCyclesIso E h₀).hom = valueMap ((L.sc n).moduleCatCyclesIso.inv a) := by
  apply (cancel_mono (L.iCycles n)).mp
  rw [Category.assoc, extendCyclesIso_hom_iCycles, ← Category.assoc, liftCycles_i,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, valueMap_comp]
  have ha := ConcreteCategory.congr_hom ((L.sc n).moduleCatCyclesIso_inv_iCycles) a
  change L.iCycles n ((L.sc n).moduleCatCyclesIso.inv a) = a.val at ha
  rw [ha]

variable {L M : CochainComplex R ℕ} (u : ∀ n, L.X n ⟶ M.X (4+n))
  (hu : ∀ n, u n ≫ M.d (4+n) (4+(n+1)) = L.d n (n+1) ≫ u (n+1))

private abbrev shiftIso (L : CochainComplex R ℕ) (n : ℕ) :=
  ((HomologicalComplex.homologyFunctor R (.up ℤ) 0).shiftIso k ((4+n : ℕ) : ℤ) (n : ℤ) (by dsimp [k]; omega)).app
    (L.extend E)

/-- On genuine cocycles the canonical derived degree shift introduces no
scalar or sign into the degree-four surface action. -/
theorem shiftedMap_cochainClass (n : ℕ) (a : cochainCocycles L n) (b : cochainCocycles M (4+n))
    (hb : u n a.val = b.val) :
    ((L.extendHomologyIso E (rfl : E.f n = (n : ℤ))).inv ≫ (shiftIso L n).inv ≫
      homologyMap (shiftedMap L M u hu) ((4+n : ℕ) : ℤ) ≫
      (M.extendHomologyIso E (rfl : E.f (4+n) = ((4+n : ℕ) : ℤ))).hom) (cochainClass L n a) =
      cochainClass M (4+n) b := by
  let d := ((4+n : ℕ) : ℤ)
  let j := (n : ℤ)
  let LA := L.extend E
  let MA := M.extend E
  let F := shiftedMap L M u hu
  have hd' : (up ℤ).next d = d+1 := (up ℤ).next_eq' rfl
  have hj' : (up ℤ).next j = j+1 := (up ℤ).next_eq' rfl
  have hL : E.f n = d + k := by change (n : ℤ) = d + k; dsimp [d, k]; omega
  have hM : E.f (4+n) = d := rfl
  let α : Q ⟶ (LA⟦k⟧).X d := valueMap a.val ≫ (L.extendXIso E hL).inv
  let β : Q ⟶ MA.X d := valueMap b.val ≫ (M.extendXIso E hM).inv
  have ha : L.d n (n+1) a.val = 0 := (mem_cochainCocycles_iff L n a.val).mp a.property
  have hα : α ≫ (LA⟦k⟧).d d (d+1) = 0 := by
    have hT : E.f (n+1) = d+1+k := by change ((n+1 : ℕ) : ℤ) = _; dsimp [d, k]; omega
    dsimp only [α]
    rw [CochainComplex.shiftFunctor_obj_d', show k.negOnePow = 1 by decide, one_smul,
      L.extend_d_eq E hL hT]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (valueMap a.val), valueMap_comp, ha]
    simp [valueMap]
  have hαβ : α ≫ F.f d = β := by
    have h := shiftedMap_f L M u hu n
    change F.f d = (L.extendXIso E hL).hom ≫ u n ≫ (M.extendXIso E hM).inv at h
    change (valueMap a.val ≫ _) ≫ F.f d = _
    rw [h, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, valueMap_comp, hb]
  have hβ : β ≫ MA.d d (d+1) = 0 := by
    rw [← hαβ, Category.assoc, F.comm, ← Category.assoc, hα, zero_comp]
  let x := (LA⟦k⟧).liftCycles α (d+1) hd' hα
  let y := MA.liftCycles β (d+1) hd' hβ
  have hxy : x ≫ cyclesMap F d = y := by
    apply (cancel_mono (MA.iCycles d)).mp
    rw [Category.assoc, cyclesMap_i, ← Category.assoc, liftCycles_i, liftCycles_i, hαβ]
  have hLa := CochainComplex.liftCycles_shift_homologyπ LA α (d+1) hd' hα j
    (by dsimp [k, d, j]; omega) (j+1) hj'
  let ρ := (L.extendHomologyIso E (rfl : E.f n = j)).inv
  let σ := (shiftIso L n).inv
  let τ := (M.extendHomologyIso E hM).hom
  have hX : x ≫ (LA⟦k⟧).homologyπ d = valueMap (cochainClass L n a) ≫ ρ ≫ σ := by
    let e := L.extendXIso E (rfl : E.f n = j)
    let b₀ := CochainComplex.shiftFunctorObjXIso LA k d j (by dsimp [k, d, j]; omega)
    have hα' : α ≫ b₀.hom = valueMap a.val ≫ e.inv := by
      have hb₀ : b₀.hom ≫ e.hom = (L.extendXIso E hL).hom := by
        exact extendXIso_transport L (hL.symm.trans (show E.f n = j from rfl)) hL rfl
      apply (cancel_mono e.hom).mp
      rw [Category.assoc, hb₀, show α = valueMap a.val ≫ (L.extendXIso E hL).inv from rfl]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hz : valueMap a.val ≫ e.inv ≫ LA.d j (j+1) = 0 := by
      have hw : E.f (n+1) = j+1 := by change ((n+1 : ℕ) : ℤ) = _; simp [j]
      have hD : LA.d j (j+1) = e.hom ≫ L.d n (n+1) ≫ (L.extendXIso E hw).inv :=
        L.extend_d_eq E (rfl : E.f n = j) hw
      rw [hD]
      rw [e.inv_hom_id_assoc, ← Category.assoc (valueMap a.val), valueMap_comp, ha]
      simp [valueMap]
    let z := LA.liftCycles (valueMap a.val ≫ e.inv) (j+1) hj' hz
    let z' := LA.liftCycles (α ≫ b₀.hom) (j+1) hj' (by rw [hα']; exact hz)
    have hzz : z' = z := by
      apply (cancel_mono (LA.iCycles j)).mp
      change LA.liftCycles _ _ _ _ ≫ LA.iCycles j = LA.liftCycles _ _ _ _ ≫ LA.iCycles j
      rw [liftCycles_i, liftCycles_i]
      exact hα'
    let I := L.extendHomologyIso E (rfl : E.f n = j)
    have hz' : z ≫ LA.homologyπ j ≫ I.hom = valueMap (cochainClass L n a) := by
      rw [homologyπ_extendHomologyIso_hom, ← Category.assoc z,
        extend_liftCocycle a (rfl : E.f n = j) hj' hz, valueMap_comp, cochainClass_eq_homologyπ]
    have ht := congrArg (· ≫ ρ ≫ σ) hz'
    change x ≫ (LA⟦k⟧).homologyπ d = z' ≫ LA.homologyπ j ≫ σ at hLa
    rw [hzz] at hLa
    rw [hLa]
    simpa only [Category.assoc, I.hom_inv_id_assoc, show ρ = I.inv from rfl] using ht
  have hY : y ≫ MA.homologyπ d ≫ τ = valueMap (cochainClass M (4+n) b) := by
    rw [homologyπ_extendHomologyIso_hom, ← Category.assoc, extend_liftCocycle b hM hd' hβ,
      valueMap_comp, cochainClass_eq_homologyπ]
  have hlin : valueMap (cochainClass L n a) ≫ ρ ≫ σ ≫ homologyMap F d ≫ τ =
      valueMap (cochainClass M (4+n) b) := by
    rw [← Category.assoc (valueMap _), ← Category.assoc (valueMap _ ≫ ρ), Category.assoc (valueMap _) ρ,
      ← hX, Category.assoc x, homologyπ_naturality_assoc, ← Category.assoc x, hxy, hY]
  have hs := ConcreteCategory.congr_hom hlin (1 : ℚ)
  change (ρ ≫ σ ≫ homologyMap F d ≫ τ) ((valueMap (cochainClass L n a)) 1) =
    (valueMap (cochainClass M (4+n) b)) 1 at hs
  rw [valueMap_apply_one, valueMap_apply_one] at hs
  exact hs

#print axioms shiftedMap_cochainClass

end

end MumfordUpstream.SurfaceShiftedCocycleClass
