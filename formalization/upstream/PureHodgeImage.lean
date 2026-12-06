import MumfordUpstream.PureHodgeTransport
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! A quotient of a pure Hodge structure by a kernel preserved by
the Hodge projectors inherits the actual quotient Hodge pieces. -/

namespace MumfordUpstream.PureHodgeTransport

open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped DirectSum TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

private abbrev Pieces {n : ℕ} (H : Pure V n) (i : ℕ × ℕ) := H.piece i.1 i.2

def pureProjector {n : ℕ} (H : Pure V n) (i : ℕ × ℕ) : Module.End ℂ (ℂ ⊗[ℚ] V) := by
  letI : DirectSum.Decomposition (Pieces H) := H.isInternal.chooseDecomposition
  exact (Pieces H i).subtype.comp
    ((DirectSum.component ℂ (ℕ × ℕ) (fun j => ↥(Pieces H j)) i).comp
      (DirectSum.decomposeLinearEquiv (Pieces H)).toLinearMap)

theorem pureProjector_apply_of_mem {n : ℕ} (H : Pure V n) (i : ℕ × ℕ)
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ Pieces H i) : pureProjector H i x = x := by
  let : DirectSum.Decomposition (Pieces H) := H.isInternal.chooseDecomposition
  change ((DirectSum.decompose (Pieces H) x i) : ℂ ⊗[ℚ] V) = x
  exact DirectSum.decompose_of_mem_same (Pieces H) hx

theorem pureProjector_apply_of_mem_ne {n : ℕ} (H : Pure V n) {i j : ℕ × ℕ}
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ Pieces H j) (h : j ≠ i) : pureProjector H i x = 0 := by
  let : DirectSum.Decomposition (Pieces H) := H.isInternal.chooseDecomposition
  change ((DirectSum.decompose (Pieces H) x i) : ℂ ⊗[ℚ] V) = 0
  exact DirectSum.decompose_of_mem_ne (Pieces H) hx h

theorem pureProjector_mem {n : ℕ} (H : Pure V n) (i : ℕ × ℕ) (x : ℂ ⊗[ℚ] V) :
    pureProjector H i x ∈ Pieces H i := by
  let : DirectSum.Decomposition (Pieces H) := H.isInternal.chooseDecomposition
  exact (DirectSum.decompose (Pieces H) x i).property

theorem eq_zero_of_pureProjectors {n : ℕ} (H : Pure V n) (x : ℂ ⊗[ℚ] V)
    (hx : ∀ i, pureProjector H i x = 0) : x = 0 := by
  let : DirectSum.Decomposition (Pieces H) := H.isInternal.chooseDecomposition
  apply (DirectSum.decomposeLinearEquiv (Pieces H)).injective
  rw [map_zero]
  exact DFinsupp.ext fun i => Subtype.ext (hx i)

private theorem mem_iSup_pieces {n : ℕ} (H : Pure V n) (x : ℂ ⊗[ℚ] V) :
    x ∈ ⨆ i, Pieces H i := by
  rw [(DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (Pieces H)).mp H.isInternal |>.2]
  exact Submodule.mem_top

/-- A map that takes each type into one specified target type has image
preserved by the target Hodge projectors. -/
theorem pureProjector_mem_range_of_typed_map {n m : ℕ} (H : Pure V n) (G : Pure W m)
    (f : V →ₗ[ℚ] W) (τ : ℕ × ℕ → ℕ × ℕ)
    (h : ∀ i, (Pieces H i).map (f.baseChange ℂ) ≤ Pieces G (τ i))
    (j : ℕ × ℕ) {z : ℂ ⊗[ℚ] W} (hz : z ∈ (f.baseChange ℂ).range) :
    pureProjector G j z ∈ (f.baseChange ℂ).range := by
  obtain ⟨x,rfl⟩ := hz
  let F := f.baseChange ℂ
  let P := pureProjector G j
  apply Submodule.iSup_induction (Pieces H) (motive := fun u => P (F u) ∈ F.range) (mem_iSup_pieces H x)
  · intro i u hu
    have hTyped : F u ∈ Pieces G (τ i) := h i ⟨u,hu,rfl⟩
    by_cases hi : τ i = j
    · rw [hi] at hTyped
      change pureProjector G j (F u) ∈ F.range
      rw [pureProjector_apply_of_mem G j hTyped]
      exact ⟨u,rfl⟩
    · change pureProjector G j (F u) ∈ F.range
      rw [pureProjector_apply_of_mem_ne G hTyped hi]
      exact F.range.zero_mem
  · rw [map_zero,map_zero]
    exact F.range.zero_mem
  · intro a b ha hb
    rw [map_add,map_add]
    exact F.range.add_mem ha hb

private theorem ker_baseChange_eq_iSup_range_of_ker_eq_iSup_range
    {ι : Type*} {U : ι → Type*} [∀ a, AddCommGroup (U a)] [∀ a, Module ℚ (U a)]
    (f : V →ₗ[ℚ] W) (g : ∀ a, U a →ₗ[ℚ] V) (h : f.ker = ⨆ a, (g a).range) :
    (f.baseChange ℂ).ker = ⨆ a, ((g a).baseChange ℂ).range := by
  let K := f.ker
  let L := ⨆ a, ((g a).baseChange ℂ).range
  have he : (f.baseChange ℂ).ker = (K.subtype.baseChange ℂ).range :=
    Module.Flat.ker_lTensor_eq ℂ ℂ f
  apply le_antisymm
  · rw [he]
    rintro _ ⟨z,rfl⟩
    change K.subtype.baseChange ℂ z ∈ L
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      rw [LinearMap.baseChange_tmul]
      have hx : (x : V) ∈ ⨆ a, (g a).range := h ▸ x.property
      apply Submodule.iSup_induction (fun a => (g a).range)
        (motive := fun y => c ⊗ₜ[ℚ] y ∈ L) hx
      · rintro a _ ⟨y,rfl⟩
        apply Submodule.mem_iSup_of_mem a
        exact ⟨c ⊗ₜ[ℚ] y, LinearMap.baseChange_tmul _ _ _⟩
      · rw [TensorProduct.tmul_zero]
        exact L.zero_mem
      · intro a b ha hb
        rw [TensorProduct.tmul_add]
        exact L.add_mem ha hb
    | add a b ha hb => rw [map_add]; exact L.add_mem ha hb
  · refine iSup_le fun a => ?_
    rintro _ ⟨z,rfl⟩
    have hfg : f.comp (g a) = 0 := by
      ext y
      have hk : g a y ∈ f.ker := h.symm ▸ Submodule.mem_iSup_of_mem a ⟨y,rfl⟩
      exact hk
    have hzero := congrArg (LinearMap.baseChange ℂ) hfg
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_zero] at hzero
    exact DFunLike.congr_fun hzero z

/-- When a rational kernel is the sum of images of maps of Hodge type,
extension of scalars preserves that equality and all Hodge projectors
preserve the resulting complex kernel. -/
theorem stableKernel_of_ker_eq_iSup_typed_maps {n : ℕ} (H : Pure V n)
    {ι : Type*} {U : ι → Type*} [∀ a, AddCommGroup (U a)] [∀ a, Module ℚ (U a)]
    (w : ι → ℕ) (G : ∀ a, Pure (U a) (w a)) (τ : ι → ℕ × ℕ → ℕ × ℕ)
    (f : V →ₗ[ℚ] W) (g : ∀ a, U a →ₗ[ℚ] V)
    (h : f.ker = ⨆ a, (g a).range)
    (hType : ∀ a i, (Pieces (G a) i).map ((g a).baseChange ℂ) ≤ Pieces H (τ a i))
    (j : ℕ × ℕ) (z : ℂ ⊗[ℚ] V) (hz : f.baseChange ℂ z = 0) :
    f.baseChange ℂ (pureProjector H j z) = 0 := by
  have hsum := ker_baseChange_eq_iSup_range_of_ker_eq_iSup_range f g h
  have hz' : z ∈ ⨆ a, ((g a).baseChange ℂ).range := hsum ▸ hz
  let K := (f.baseChange ℂ).ker
  change pureProjector H j z ∈ K
  apply Submodule.iSup_induction (fun a => ((g a).baseChange ℂ).range)
    (motive := fun x => pureProjector H j x ∈ K) hz'
  · intro a x hx
    change pureProjector H j x ∈ (f.baseChange ℂ).ker
    exact hsum.symm ▸ Submodule.mem_iSup_of_mem a
      (pureProjector_mem_range_of_typed_map (G a) H (g a) (τ a) (hType a) j hx)
  · rw [map_zero]
    exact K.zero_mem
  · intro a b ha hb
    rw [map_add]
    exact K.add_mem ha hb

theorem baseChange_conjugate (f : V →ₗ[ℚ] W) (a : ℂ ⊗[ℚ] V) :
    f.baseChange ℂ (conjugate V a) = conjugate W (f.baseChange ℂ a) := by
  refine TensorProduct.inductionOn a ?_ ?_
  · intro z v
    rw [conjugate_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,conjugate_tmul]
  · intro x y hx hy
    simp only [map_add,hx,hy]

variable {n : ℕ} (H : Pure V n) (f : V →ₗ[ℚ] W)

/-- The quotient pieces are the actual complexified images of the
prescribed Hodge pieces. -/
def pureImagePiece (i : ℕ × ℕ) : Submodule ℂ (ℂ ⊗[ℚ] W) := (Pieces H i).map (f.baseChange ℂ)

theorem pureImagePiece_iSupIndep
    (hKer : ∀ i : ℕ × ℕ, ∀ x, f.baseChange ℂ x = 0 → f.baseChange ℂ (pureProjector H i x) = 0) :
    iSupIndep (pureImagePiece H f) := by
  intro i
  rw [Submodule.disjoint_def]
  intro z hz hOther
  let F := f.baseChange ℂ
  have hMap : (⨆ j ≠ i, pureImagePiece H f j) =
      (⨆ j ≠ i, Pieces H j).map F := by
    simp only [pureImagePiece,Submodule.map_iSup,F]
  rw [hMap] at hOther
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨y,hy,hyEq⟩ := hOther
  have hZero : F (x-y) = 0 := by rw [map_sub,hyEq,sub_self]
  have hOtherZero : pureProjector H i y = 0 := by
    have hLe : (⨆ j ≠ i, Pieces H j) ≤ (pureProjector H i).ker := by
      refine iSup₂_le (fun j hji z hz => ?_)
      exact pureProjector_apply_of_mem_ne H hz hji
    exact hLe hy
  have h := hKer i (x-y) hZero
  rwa [map_sub,pureProjector_apply_of_mem H i hx,hOtherZero,sub_zero] at h

theorem pureImagePiece_iSup_eq_range :
    (⨆ i, pureImagePiece H f i) = (f.baseChange ℂ).range := by
  have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (Pieces H)).mp H.isInternal
  simp only [pureImagePiece,← Submodule.map_iSup,h.2,Submodule.map_top]

private theorem pureImagePiece_iSup_eq_top (hf : Function.Surjective f) :
    (⨆ i, pureImagePiece H f i) = ⊤ :=
  (pureImagePiece_iSup_eq_range H f).trans
    (LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective ℂ hf))

/-- A piecewise inclusion of internal decompositions of the same
subspace is equality on each piece. -/
theorem independentPiece_eq_of_le_of_iSup_eq {ι : Type*} (P Q : ι → Submodule ℂ (ℂ ⊗[ℚ] W))
    (hPQ : ∀ i, P i ≤ Q i) (hSup : (⨆ i, P i) = ⨆ i, Q i) (hQ : iSupIndep Q) (i : ι) : P i = Q i := by
  classical
  apply le_antisymm (hPQ i)
  intro x hx
  have hsplit : (⨆ j, P j) ≤ P i ⊔ ⨆ j ≠ i, P j := by
    refine iSup_le fun j => ?_
    by_cases hij : j = i
    · subst j
      exact le_sup_left
    · have hj : P j ≤ ⨆ k : ι, ⨆ (_ : k ≠ i), P k :=
        le_iSup_of_le j (le_iSup (fun _ : j ≠ i => P j) hij)
      exact hj.trans le_sup_right
  have hx' : x ∈ P i ⊔ ⨆ j ≠ i, P j := hsplit (hSup.symm ▸ Submodule.mem_iSup_of_mem i hx)
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx'
  have hb' : b ∈ Q i := by
    rw [eq_sub_of_add_eq' hab]
    exact (Q i).sub_mem hx (hPQ i ha)
  have hother : (⨆ j ≠ i, P j) ≤ ⨆ j ≠ i, Q j := iSup₂_mono (fun j _ => hPQ j)
  have hzero : b = 0 := Submodule.disjoint_def.mp (hQ i) b hb' (hother hb)
  rw [hzero,add_zero] at hab
  exact hab ▸ ha

theorem baseChange_range_mono {V' : Type*} [AddCommGroup V'] [Module ℚ V']
    (f : V →ₗ[ℚ] W) (g : V' →ₗ[ℚ] W) (h : f.range ≤ g.range) :
    (f.baseChange ℂ).range ≤ (g.baseChange ℂ).range := by
  rintro _ ⟨z,rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨y,hy⟩ := h (LinearMap.mem_range_self f x)
    exact ⟨c ⊗ₜ[ℚ] y, by rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,hy]⟩
  | add a b ha hb =>
    rw [map_add]
    exact (g.baseChange ℂ).range.add_mem ha hb

/-- Images of the Hodge pieces coincide under a factorization by a
Hodge map, provided the two rational maps have the same image and the
larger source has a Hodge-stable kernel. -/
theorem pureImagePiece_eq_of_factor {V' : Type*} [AddCommGroup V'] [Module ℚ V'] {n : ℕ}
    (H : Pure V n) (G : Pure V' n) (f : V →ₗ[ℚ] W) (g : V' →ₗ[ℚ] W) (a : V →ₗ[ℚ] V')
    (h : g.comp a = f) (hR : f.range = g.range)
    (hA : ∀ i, (Pieces H i).map (a.baseChange ℂ) ≤ Pieces G i)
    (hKer : ∀ i x, g.baseChange ℂ x = 0 → g.baseChange ℂ (pureProjector G i x) = 0)
    (i : ℕ × ℕ) : pureImagePiece H f i = pureImagePiece G g i := by
  apply independentPiece_eq_of_le_of_iSup_eq _ _ ?_ ?_ (pureImagePiece_iSupIndep G g hKer)
  · intro j
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨a.baseChange ℂ x,hA j ⟨x,hx,rfl⟩,?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]
  · rw [pureImagePiece_iSup_eq_range, pureImagePiece_iSup_eq_range]
    exact le_antisymm (baseChange_range_mono f g hR.le) (baseChange_range_mono g f hR.ge)

def pureOfSurjectiveWithStableKernel (hf : Function.Surjective f)
    (hKer : ∀ i : ℕ × ℕ, ∀ x, f.baseChange ℂ x = 0 → f.baseChange ℂ (pureProjector H i x) = 0) :
    Pure W n where
  piece p q := pureImagePiece H f (p,q)
  piece_eq_bot_of_add_ne p q hpq := by
    change (H.piece p q).map _ = ⊥
    rw [H.piece_eq_bot_of_add_ne p q hpq,Submodule.map_bot]
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (pureImagePiece_iSupIndep H f hKer) (pureImagePiece_iSup_eq_top H f hf)
  conjugate_mem_iff p q x := by
    constructor
    · rintro ⟨y,hy,hFy⟩
      refine ⟨conjugate V y,(H.conjugate_mem_iff q p y).mpr hy,?_⟩
      rw [baseChange_conjugate,hFy,conjugate_conjugate]
    · rintro ⟨y,hy,rfl⟩
      exact ⟨conjugate V y,(H.conjugate_mem_iff p q y).mpr hy,baseChange_conjugate f y⟩

theorem map_hodgeClasses_le_of_maps_middle {p : ℕ}
    (H₁ : Pure V (2*p)) (H₂ : Pure W (2*p)) (f : V →ₗ[ℚ] W)
    (h : (H₁.piece p p).map (f.baseChange ℂ) ≤ H₂.piece p p) :
    (H₁.hodgeClasses p).map f ≤ H₂.hodgeClasses p := by
  rintro _ ⟨v,hv,rfl⟩
  change ofBase ℚ W (f v) ∈ H₂.piece p p
  have hv' : ofBase ℚ V v ∈ H₁.piece p p := hv
  exact h ⟨ofBase ℚ V v,hv',LinearMap.baseChange_tmul f 1 v⟩

theorem map_hodgeClasses_eq_of_rational_section {p : ℕ}
    (H₁ : Pure V (2*p)) (H₂ : Pure W (2*p)) (f : V →ₗ[ℚ] W) (g : W →ₗ[ℚ] V)
    (hg : f.comp g = LinearMap.id)
    (hfH : (H₁.piece p p).map (f.baseChange ℂ) ≤ H₂.piece p p)
    (hgH : (H₂.piece p p).map (g.baseChange ℂ) ≤ H₁.piece p p) :
    (H₁.hodgeClasses p).map f = H₂.hodgeClasses p := by
  apply le_antisymm (map_hodgeClasses_le_of_maps_middle H₁ H₂ f hfH)
  intro w hw
  have hw' : g w ∈ H₁.hodgeClasses p :=
    map_hodgeClasses_le_of_maps_middle H₂ H₁ g hgH ⟨w,hw,rfl⟩
  exact ⟨g w,hw',DFunLike.congr_fun hg w⟩

private theorem baseChange_orthogonal_of_mem {B : LinearMap.BilinForm ℚ V}
    {K L : Submodule ℚ V} (h : L ≤ B.orthogonal K)
    (a : ℂ ⊗[ℚ] K) (b : ℂ ⊗[ℚ] L) :
    B.baseChange ℂ (K.subtype.baseChange ℂ a) (L.subtype.baseChange ℂ b) = 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul z x =>
    induction b using TensorProduct.inductionOn with
    | tmul w y =>
      have hz : B (K.subtype x) (L.subtype y) = 0 := h y.property x x.property
      simp only [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hz, zero_smul]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc, add_zero]

/-- A polarization pairs complementary Hodge types, and pairing a nonzero
homogeneous vector with its complex conjugate is nonzero. These are the
properties needed to split a pure Hodge quotient. -/
structure PurePolarization {n : ℕ} (H : Pure V n) where
  form : LinearMap.BilinForm ℚ V
  reflexive : form.IsRefl
  projector_adjoint : ∀ (i : ℕ × ℕ) x y,
    form.baseChange ℂ (pureProjector H i x) y =
      form.baseChange ℂ x (pureProjector H i.swap y)
  conjugate_nonzero : ∀ (i : ℕ × ℕ) {x : ℂ ⊗[ℚ] V},
    x ∈ Pieces H i → x ≠ 0 → form.baseChange ℂ (conjugate V x) x ≠ 0

private theorem complex_radical_eq_zero (P : PurePolarization H)
    (f : V →ₗ[ℚ] W)
    (hKer : ∀ i, ∀ x, f.baseChange ℂ x = 0 → f.baseChange ℂ (pureProjector H i x) = 0)
    {x : ℂ ⊗[ℚ] V} (hx : f.baseChange ℂ x = 0)
    (hOrth : ∀ y, f.baseChange ℂ y = 0 → P.form.baseChange ℂ y x = 0) : x = 0 := by
  apply eq_zero_of_pureProjectors H x
  intro i
  by_contra hn
  let y := conjugate V (pureProjector H i x)
  have hy : y ∈ Pieces H i.swap :=
    (H.conjugate_mem_iff i.2 i.1 _).mpr (pureProjector_mem H i x)
  have hyK : f.baseChange ℂ y = 0 := by
    dsimp only [y]
    rw [baseChange_conjugate, hKer i x hx, map_zero]
  apply P.conjugate_nonzero i (pureProjector_mem H i x) hn
  have h := P.projector_adjoint i.swap y x
  rw [pureProjector_apply_of_mem H i.swap hy, Prod.swap_swap, hOrth y hyK] at h
  exact h.symm

private theorem rational_kernel_nondegenerate (P : PurePolarization H)
    (f : V →ₗ[ℚ] W)
    (hKer : ∀ i, ∀ x, f.baseChange ℂ x = 0 → f.baseChange ℂ (pureProjector H i x) = 0) :
    (P.form.restrict f.ker).Nondegenerate := by
  have key (x : f.ker) (hx : ∀ y : f.ker, P.form (y : V) (x : V) = 0) : x = 0 := by
    apply Subtype.ext
    apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ V (x : V) (A := ℂ)).mp
    apply complex_radical_eq_zero H P f hKer
    · rw [LinearMap.baseChange_tmul, LinearMap.mem_ker.mp x.property, TensorProduct.tmul_zero]
    · intro y hy
      obtain ⟨a, rfl⟩ : y ∈ (f.ker.subtype.baseChange ℂ).range := by
        have eq : (f.baseChange ℂ).ker = (f.ker.subtype.baseChange ℂ).range :=
          Module.Flat.ker_lTensor_eq ℂ ℂ f
        exact eq ▸ hy
      clear hy
      induction a using TensorProduct.inductionOn with
      | tmul z y => simp [LinearMap.BilinForm.baseChange_tmul, hx y]
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  exact ⟨fun x hx => key x (fun y => P.reflexive _ _ (hx y)), key⟩

/-- The quotient by a kernel preserved by the Hodge projectors admits a
rational Hodge section. The section is the inverse of the quotient map on
the polarization-orthogonal complement of its kernel. -/
theorem exists_pureSection_of_stableKernel [FiniteDimensional ℚ V]
    (P : PurePolarization H) (hf : Function.Surjective f)
    (hKer : ∀ i, ∀ x, f.baseChange ℂ x = 0 → f.baseChange ℂ (pureProjector H i x) = 0) :
    ∃ g : W →ₗ[ℚ] V, f.comp g = LinearMap.id ∧
      ∀ i, (pureImagePiece H f i).map (g.baseChange ℂ) ≤ Pieces H i := by
  let K := f.ker
  let L := P.form.orthogonal K
  have hcomp : IsCompl K L := P.form.isCompl_orthogonal_of_restrict_nondegenerate
    P.reflexive (rational_kernel_nondegenerate H P f hKer)
  let r : L →ₗ[ℚ] W := f.comp L.subtype
  have hr : Function.Bijective r := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply sub_eq_zero.mp
      have hk : (x : V) - y ∈ K := LinearMap.mem_ker.mpr (by
        rw [map_sub, sub_eq_zero]
        exact hxy)
      exact Submodule.disjoint_def.mp hcomp.disjoint _ hk (L.sub_mem x.property y.property)
    · intro w
      obtain ⟨x, rfl⟩ := hf w
      obtain ⟨u, v, huv, _⟩ := Submodule.existsUnique_add_of_isCompl hcomp x
      refine ⟨v, ?_⟩
      have hu : f (u : V) = 0 := u.property
      change f (v : V) = f x
      simpa only [map_add, hu, zero_add] using congrArg f huv
  let e : L ≃ₗ[ℚ] W := LinearEquiv.ofBijective r hr
  let g := L.subtype.comp e.symm.toLinearMap
  have hg : f.comp g = LinearMap.id := by
    ext w
    exact e.apply_symm_apply w
  refine ⟨g, hg, ?_⟩
  intro i v hv
  obtain ⟨w,⟨x,hx,rfl⟩,rfl⟩ := hv
  let a := g.baseChange ℂ (f.baseChange ℂ x)
  have ha : f.baseChange ℂ a = f.baseChange ℂ x := by
    have eq := congrArg (LinearMap.baseChange ℂ) hg
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at eq
    exact DFunLike.congr_fun eq _
  have hdiff : f.baseChange ℂ (a - pureProjector H i a) = 0 := by
    have hk : f.baseChange ℂ (a - x) = 0 := by rw [map_sub, ha, sub_self]
    have h := hKer i (a - x) hk
    rw [map_sub, pureProjector_apply_of_mem H i hx, map_sub, sub_eq_zero] at h
    rw [map_sub, ha, h, sub_self]
  have orth (y : ℂ ⊗[ℚ] V) (hy : f.baseChange ℂ y = 0) :
      P.form.baseChange ℂ y a = 0 := by
    have hy' : y ∈ (K.subtype.baseChange ℂ).range := by
      have eq : (f.baseChange ℂ).ker = (K.subtype.baseChange ℂ).range :=
        Module.Flat.ker_lTensor_eq ℂ ℂ f
      exact eq ▸ hy
    obtain ⟨b, rfl⟩ := hy'
    simp only [a, g, LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact baseChange_orthogonal_of_mem (le_refl L) b _
  have hz : a - pureProjector H i a = 0 := by
    apply complex_radical_eq_zero H P f hKer hdiff
    intro y hy
    have adj := P.projector_adjoint i.swap y a
    rw [Prod.swap_swap] at adj
    rw [map_sub, orth y hy, ← adj, orth _ (hKer i.swap y hy), sub_self]
  rw [show g.baseChange ℂ (f.baseChange ℂ x) = pureProjector H i a from sub_eq_zero.mp hz]
  exact pureProjector_mem H i a

/-- Rational Hodge classes in the pure quotient lift to rational Hodge
classes in the source. -/
theorem map_hodgeClasses_eq_pureQuotient {p : ℕ} [FiniteDimensional ℚ V]
    (H : Pure V (2*p)) (P : PurePolarization H) (f : V →ₗ[ℚ] W) (hf : Function.Surjective f)
    (hKer : ∀ i, ∀ x, f.baseChange ℂ x = 0 → f.baseChange ℂ (pureProjector H i x) = 0) :
    (H.hodgeClasses p).map f = (pureOfSurjectiveWithStableKernel H f hf hKer).hodgeClasses p := by
  obtain ⟨g,hg,hgH⟩ := exists_pureSection_of_stableKernel H f P hf hKer
  exact map_hodgeClasses_eq_of_rational_section H _ f g hg le_rfl (hgH (p,p))

#print axioms pureOfSurjectiveWithStableKernel
#print axioms pureImagePiece_eq_of_factor
#print axioms stableKernel_of_ker_eq_iSup_typed_maps
#print axioms exists_pureSection_of_stableKernel
#print axioms map_hodgeClasses_eq_pureQuotient

end
end MumfordUpstream.PureHodgeTransport
