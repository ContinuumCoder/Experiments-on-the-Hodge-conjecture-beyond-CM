import MumfordUpstream.LocalSystemMonodromySection

/-! A stalk factorization through a finite-monodromy coefficient system
descends to a morphism of actual local systems. -/

namespace MumfordUpstream

open CategoryTheory TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.SimplyConnectedLocalSheaf
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.{0} ℚ

private theorem linear_factor_of_kernel_le {M N P : Q} (a : M →ₗ[ℚ] N) (q : M →ₗ[ℚ] P)
    (h : a.ker ≤ q.ker) : ∃ r : N →ₗ[ℚ] P, ∀ x, r (a x) = q x := by
  let i : a.range →ₗ[ℚ] N := a.range.subtype
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let r := (a.ker.liftQ q h).comp (a.quotKerEquivRange.symm.toLinearMap.comp p)
  refine ⟨r,?_⟩
  intro x
  let y : a.range := ⟨a x, LinearMap.mem_range_self a x⟩
  have hy : p (a x) = y := DFunLike.congr_fun hp y
  change a.ker.liftQ q h (a.quotKerEquivRange.symm (p (a x))) = q x
  rw [hy, a.quotKerEquivRange_symm_apply_image]
  rfl

private theorem finite_group_factorization {G H : Type} [Group G] [Group H] [Fintype H]
    {M N P : Q} (p : G →* H) (hp : Function.Surjective p)
    (τ : G →* M ≃ₗ[ℚ] M) (ρ : H →* N ≃ₗ[ℚ] N) (σ : H →* P ≃ₗ[ℚ] P)
    (a : M →ₗ[ℚ] N) (q : M →ₗ[ℚ] P)
    (ha : ∀ g x, a (τ g x) = ρ (p g) (a x))
    (hq : ∀ g x, q (τ g x) = σ (p g) (q x))
    (h : a.ker ≤ q.ker) :
    ∃ r : N →ₗ[ℚ] P, (∀ g x, r (ρ g x) = σ g (r x)) ∧ ∀ x, r (a x) = q x := by
  classical
  obtain ⟨r₀,hr₀⟩ := linear_factor_of_kernel_le a q h
  let r : N →ₗ[ℚ] P :=
    (Fintype.card H : ℚ)⁻¹ • ∑ g : H, (σ g⁻¹).toLinearMap.comp (r₀.comp (ρ g).toLinearMap)
  have hr (x : N) : r x = (Fintype.card H : ℚ)⁻¹ • ∑ g : H, σ g⁻¹ (r₀ (ρ g x)) := by
    simp only [r, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine ⟨r,?_,?_⟩
  · intro k x
    simp only [hr, map_smul, map_sum]
    congr 1
    refine Fintype.sum_bijective (· * k) (Group.mulRight_bijective k) _ _ fun g => ?_
    rw [ρ.map_mul, mul_inv_rev, σ.map_mul]
    simp only [LinearEquiv.mul_apply]
    have hInv (z : P) : σ k (σ k⁻¹ z) = z := by
      rw [← LinearEquiv.mul_apply, ← σ.map_mul, mul_inv_cancel, σ.map_one]
      rfl
    rw [hInv]
  · intro x
    rw [hr]
    have hTerm (g : H) : σ g⁻¹ (r₀ (ρ g (a x))) = q x := by
      obtain ⟨j,rfl⟩ := hp g
      rw [← ha j x, hr₀, hq, ← LinearEquiv.mul_apply, ← σ.map_mul,
        inv_mul_cancel, σ.map_one]
      rfl
    simp only [hTerm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have hCard : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [inv_mul_cancel₀ hCard, one_smul]

/-- Factor a morphism of rational local systems through a second one
when the latter detects its kernel at the chosen stalk and both
coefficient targets have finite monodromy. -/
theorem exists_localSystem_factorization_of_stalk_kernel
    {S : TopCat.{0}} {s : S} (frame : StalkMonodromyFullFaithful S s)
    {M N P : RationalSheaves S} (hM : HasLocalGermBasis M) (hN : HasLocalGermBasis N)
    (hP : HasLocalGermBasis P) (a : M ⟶ N) (q : M ⟶ P)
    (hNfinite : (Set.range (frame.representation N hN)).Finite)
    (hPfinite : (Set.range (frame.representation P hP)).Finite)
    (hKer : ((rationalStalkFunctor s).map a).hom.ker ≤ ((rationalStalkFunctor s).map q).hom.ker) :
    ∃ r : N ⟶ P, a ≫ r = q := by
  let ST := rationalStalkFunctor s
  let ρ := frame.representation N hN
  let σ := frame.representation P hP
  let k := ρ.prod σ
  let K := k.range
  have hK : (Set.range k).Finite := (hNfinite.prod hPfinite).subset
    (by rintro _ ⟨g,rfl⟩; exact ⟨⟨g,rfl⟩,⟨g,rfl⟩⟩)
  let _ : Fintype K := hK.fintype
  let p := k.rangeRestrict
  let ρ₀ := (MonoidHom.fst _ _).comp K.subtype
  let σ₀ := (MonoidHom.snd _ _).comp K.subtype
  have hp : Function.Surjective p := by rintro ⟨_,⟨g,rfl⟩⟩; exact ⟨g,rfl⟩
  obtain ⟨r,hr,hq⟩ := finite_group_factorization p hp (frame.representation M hM) ρ₀ σ₀
    (ST.map a).hom (ST.map q).hom (frame.intertwines hM hN a) (frame.intertwines hM hP q) hKer
  obtain ⟨t,ht⟩ := frame.full hN hP r (fun g x => hr (p g) x)
  refine ⟨t,frame.faithful hM hP _ _ ?_⟩
  rw [ST.map_comp a t]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (ST.map t).hom ((ST.map a).hom x) = (ST.map q).hom x
  rw [ht]
  exact hq x

#print axioms exists_localSystem_factorization_of_stalk_kernel

/-- If finitely many local systems with finite monodromy jointly detect
the kernel of a quotient at a stalk, the quotient factors as a sum of
morphisms through the individual tests. -/
theorem exists_localSystem_factorization_of_finite_stalk_tests
    {S : TopCat.{0}} {s : S} (frame : StalkMonodromyFullFaithful S s)
    {I : Type} [Fintype I] {M P : RationalSheaves S} (N : I → RationalSheaves S)
    (hM : HasLocalGermBasis M) (hN : ∀ i, HasLocalGermBasis (N i)) (hP : HasLocalGermBasis P)
    (a : ∀ i, M ⟶ N i) (q : M ⟶ P)
    (hNfinite : ∀ i, (Set.range (frame.representation (N i) (hN i))).Finite)
    (hPfinite : (Set.range (frame.representation P hP)).Finite)
    (hKer : ∀ x : (rationalStalkFunctor s).obj M,
      (∀ i, (rationalStalkFunctor s).map (a i) x = 0) → (rationalStalkFunctor s).map q x = 0) :
    ∃ r : ∀ i, N i ⟶ P, ∑ i, a i ≫ r i = q := by
  classical
  let ST := rationalStalkFunctor s
  let G := FundamentalGroup S s
  let ρ (i : I) := frame.representation (N i) (hN i)
  let σ := frame.representation P hP
  let k := (MonoidHom.pi ρ).prod σ
  let K := k.range
  have hPi : (Set.pi Set.univ (fun i => Set.range (ρ i))).Finite := Set.Finite.pi hNfinite
  have hK : (Set.range k).Finite := (hPi.prod hPfinite).subset
    (by rintro _ ⟨g,rfl⟩; exact ⟨fun i _ => ⟨g,rfl⟩,⟨g,rfl⟩⟩)
  let _ : Fintype K := hK.fintype
  let p := k.rangeRestrict
  have hp : Function.Surjective p := by rintro ⟨_,⟨g,rfl⟩⟩; exact ⟨g,rfl⟩
  let A := LinearMap.pi (fun i => (ST.map (a i)).hom)
  let σ₀ := (MonoidHom.snd _ _).comp K.subtype
  let ρ₀ : K →* ((∀ i : I, ST.obj (N i)) ≃ₗ[ℚ] (∀ i : I, ST.obj (N i))) :=
    { toFun := fun (g : K) => LinearEquiv.piCongrRight (fun i => g.val.1 i)
      map_one' := by ext x i; rfl
      map_mul' := fun g h => by ext x i; rfl }
  have hA (g : G) (x : ST.obj M) : A (frame.representation M hM g x) = ρ₀ (p g) (A x) := by
    funext i
    exact frame.intertwines hM (hN i) (a i) g x
  have hKA : A.ker ≤ (ST.map q).hom.ker := by
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    exact LinearMap.mem_ker.mpr (hKer x (fun i => congrFun hz i))
  obtain ⟨b,hb,hq⟩ := finite_group_factorization (N := ModuleCat.of ℚ (∀ i : I, ST.obj (N i)))
    p hp (frame.representation M hM) ρ₀ σ₀
    A (ST.map q).hom hA (frame.intertwines hM hP q) hKA
  let bᵢ (i : I) := b.comp (LinearMap.single ℚ (fun j => (ST.obj (N j) : Type)) i)
  have hbi (i : I) (g : G) (x : ST.obj (N i)) :
      bᵢ i (ρ i g x) = σ g (bᵢ i x) := by
    have hx : ρ₀ (p g) ((LinearMap.single ℚ (fun j => (ST.obj (N j) : Type)) i) x) =
        (LinearMap.single ℚ (fun j => (ST.obj (N j) : Type)) i) (ρ i g x) := by
      ext j
      by_cases h : i = j
      · subst j
        change ρ i g ((LinearMap.single ℚ (fun j => (ST.obj (N j) : Type)) i) x i) =
          (LinearMap.single ℚ (fun j => (ST.obj (N j) : Type)) i) (ρ i g x) i
        simp
      · change ρ j g ((LinearMap.single ℚ (fun j => (ST.obj (N j) : Type)) i) x j) =
          (LinearMap.single ℚ (fun j => (ST.obj (N j) : Type)) i) (ρ i g x) j
        simp [Ne.symm h]
    exact (congrArg b hx).symm.trans (hb (p g) _)
  choose r hr using fun i => frame.full (hN i) hP (bᵢ i) (hbi i)
  refine ⟨r,frame.faithful hM hP _ _ ?_⟩
  let _ : ST.Additive := by
    dsimp only [ST, rationalStalkFunctor]
    infer_instance
  rw [Functor.map_sum]
  simp only [Functor.map_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (∑ i, ST.map (a i) ≫ ST.map (r i)).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  have hSum : ∑ i, (ST.map (a i) ≫ ST.map (r i)).hom x =
      ∑ i, bᵢ i ((ST.map (a i)).hom x) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact DFunLike.congr_fun (hr i) _
  rw [hSum, ← hq x]
  change (∑ i, b ((LinearMap.single ℚ (fun j => (ST.obj (N j) : Type)) i) (A x i))) = b (A x)
  rw [← map_sum]
  apply congrArg b
  exact Finset.univ_sum_single (A x)

#print axioms exists_localSystem_factorization_of_finite_stalk_tests

/-- If the tested map is a quotient on the stalk, the finite
monodromies of the tests already imply finite quotient monodromy. -/
theorem finite_monodromy_of_joint_stalk_tests
    {S : TopCat.{0}} {s : S} (frame : StalkMonodromyFullFaithful S s)
    {I : Type} [Fintype I] {M P : RationalSheaves S} (N : I → RationalSheaves S)
    (hM : HasLocalGermBasis M) (hN : ∀ i, HasLocalGermBasis (N i)) (hP : HasLocalGermBasis P)
    (a : ∀ i, M ⟶ N i) (q : M ⟶ P)
    (hNfinite : ∀ i, (Set.range (frame.representation (N i) (hN i))).Finite)
    (hq : Function.Surjective ((rationalStalkFunctor s).map q).hom)
    (hKer : ∀ x : (rationalStalkFunctor s).obj M,
      (∀ i, (rationalStalkFunctor s).map (a i) x = 0) → (rationalStalkFunctor s).map q x = 0) :
    (Set.range (frame.representation P hP)).Finite := by
  classical
  let ST := rationalStalkFunctor s
  let ρ (i : I) := frame.representation (N i) (hN i)
  let σ := frame.representation P hP
  let τ := frame.representation M hM
  letI (i : I) : Finite (Set.range (ρ i)) := hNfinite i
  let encode (v : Set.range σ) (i : I) : Set.range (ρ i) :=
    ⟨ρ i v.property.choose,Set.mem_range_self _⟩
  have hInjective : Function.Injective encode := by
    intro v w hvw
    apply Subtype.ext
    rw [← v.property.choose_spec, ← w.property.choose_spec]
    apply LinearEquiv.ext
    intro u
    obtain ⟨x,rfl⟩ := hq u
    let g := v.property.choose
    let h := w.property.choose
    have hTest (i : I) : (ST.map (a i)) (τ g x - τ h x) = 0 := by
      have hEq : ρ i g = ρ i h := congrArg (fun f => (f i).val) hvw
      rw [map_sub, frame.intertwines hM (hN i) (a i), frame.intertwines hM (hN i) (a i), hEq, sub_self]
    have hTestQ := hKer (τ g x - τ h x) hTest
    rw [map_sub, frame.intertwines hM hP q, frame.intertwines hM hP q, sub_eq_zero] at hTestQ
    exact hTestQ
  letI : Finite (Set.range σ) := Finite.of_injective encode hInjective
  exact Set.toFinite _

#print axioms finite_monodromy_of_joint_stalk_tests

end

end MumfordUpstream

