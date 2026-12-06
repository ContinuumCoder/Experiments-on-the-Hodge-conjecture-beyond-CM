import MumfordUpstream.GaussianWeierstrassFixedAffinePresentation
import MumfordUpstream.GaussianWeierstrassSpecialization
import Mumford.LocalizedQuadraticCover

/-! The fixed affine equation of the original Gaussian family and its
normalized quartic equation present the same ring. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford.Cubic Mumford.QuadraticCover Mumford.PolynomialParameter

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

private abbrev Base := MvPolynomial (Fin 4) ℂ
private abbrev s : Base := MvPolynomial.X 3
private abbrev Xs : Fin 4 → Base := MvPolynomial.X
private abbrev P (p : IncidenceIndex → ℂ) : Base := fixedIncidenceBlock p Xs Sum.inl
private abbrev Q (p : IncidenceIndex → ℂ) : Base := fixedIncidenceBlock p Xs Sum.inr

def gaussianFixedNormalizedRadicand (p : IncidenceIndex → ℂ) (c : ℂ) : Base :=
  algebraMap ℂ Base c * gaussianUntwistedRadicand (algebraMap ℂ Base c) s (P p) (Q p)

def gaussianFixedNormalizedDenominator (p : IncidenceIndex → ℂ) : Base :=
  P p * Q p * (s * (s - 1))

abbrev GaussianFixedQuadraticAlgebra (p : IncidenceIndex → ℂ) (c : ℂ) :=
  RootAlgebra (gaussianFixedNormalizedRadicand p c)

abbrev GaussianFixedNormalizedRing (p : IncidenceIndex → ℂ) (c : ℂ) :=
  LocalizedRootAlgebra (gaussianFixedNormalizedRadicand p c) (gaussianFixedNormalizedDenominator p)

private abbrev B := WeierstrassOpenRing
private abbrev G := GaussianFixedWeierstrassRing
private abbrev N := GaussianFixedNormalizedRing
private abbrev rad := gaussianFixedNormalizedRadicand
private abbrev den := gaussianFixedNormalizedDenominator
private abbrev q := gaussianFixedWeierstrassSpecialization
private abbrev ord (p : IncidenceIndex → ℂ) (c : ℂ) : N p c := localizedRoot (rad p c) (den p)

private theorem rad_map {S : Type} [CommRing S] [Algebra ℂ S] (p : IncidenceIndex → ℂ)
    (c : ℂ) (f : Base →ₐ[ℂ] S) :
    f (rad p c) = algebraMap ℂ S c * gaussianUntwistedRadicand (algebraMap ℂ S c) (f s)
      (fixedIncidenceBlock p (f ∘ Xs) Sum.inl) (fixedIncidenceBlock p (f ∘ Xs) Sum.inr) := by
  simp only [rad,gaussianFixedNormalizedRadicand,gaussianUntwistedRadicand,map_mul,map_sub,map_add,map_one,
    map_pow,AlgHom.commutes,P,Q,fixedIncidenceBlock_map]

private theorem den_map {S : Type} [CommRing S] [Algebra ℂ S] (p : IncidenceIndex → ℂ)
    (f : Base →ₐ[ℂ] S) :
    f (den p) = fixedIncidenceBlock p (f ∘ Xs) Sum.inl * fixedIncidenceBlock p (f ∘ Xs) Sum.inr *
      (f s * (f s - 1)) := by
  simp only [den,gaussianFixedNormalizedDenominator,map_mul,map_sub,map_one,P,Q,fixedIncidenceBlock_map]

private abbrev nBase (p : IncidenceIndex → ℂ) (c : ℂ) : Base →ₐ[ℂ] N p c := Algebra.algHom ℂ _ _
private def gBase (p : IncidenceIndex → ℂ) (c : ℂ) : Base →ₐ[ℂ] G p c :=
  MvPolynomial.aeval (fun i => q p c (openBase p (MvPolynomial.X i.castSucc)))

private theorem gBase_apply_X (p : IncidenceIndex → ℂ) (c : ℂ) (i : Fin 4) :
    gBase p c (Xs i) = q p c (openBase p (MvPolynomial.X i.castSucc)) :=
  MvPolynomial.aeval_X _ i

private theorem gBase_den (p : IncidenceIndex → ℂ) (c : ℂ) : IsUnit (gBase p c (den p)) := by
  have h := (weierstrassFixedCoordinates_of_algHom p (q p c)).1
  simpa only [den_map,Function.comp_def,show s = Xs 3 from rfl,gBase_apply_X] using h

private theorem gBase_rad (p : IncidenceIndex → ℂ) (c : ℂ) :
    (q p c (gaussianNormalizedOrdinate p))^2 = gBase p c (rad p c) := by
  have h := (weierstrassFixedCoordinates_of_algHom p (q p c)).2
  rw [gaussianFixedWeierstrassSpecialization_parameter] at h
  rw [rad_map,Function.comp_def,show s = Xs 3 from rfl]
  simp only [gBase_apply_X]
  exact h

def gaussianFixedNormalizedToWeierstrass (p : IncidenceIndex → ℂ) (c : ℂ) : N p c →ₐ[ℂ] G p c :=
  localizedRootLift (rad p c) (den p) (gBase p c) (q p c (gaussianNormalizedOrdinate p))
    (gBase_rad p c) (gBase_den p c)

theorem gaussianFixedNormalizedToWeierstrass_base (p : IncidenceIndex → ℂ) (c : ℂ) (q₀ : Base) :
    gaussianFixedNormalizedToWeierstrass p c (algebraMap Base (N p c) q₀) =
      q p c (openBase p (MvPolynomial.rename Fin.castSucc q₀)) := by
  rw [gaussianFixedNormalizedToWeierstrass,localizedRootLift_base]
  let F : WeierstrassBase →ₐ[ℂ] G p c :=
    {toRingHom := (q p c).toRingHom.comp (openBase p)
     commutes' := fun z => (q p c).commutes z}
  change gBase p c q₀ = (F.comp (MvPolynomial.rename Fin.castSucc)) q₀
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [gBase_apply_X, AlgHom.comp_apply,MvPolynomial.rename_X]
  rfl

private theorem norm_exists (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    ∃! χ : B p →ₐ[ℂ] N p c,
      (∀ i : Fin 4, χ (openBase p (MvPolynomial.X i.castSucc)) = nBase p c (Xs i)) ∧
      χ (weierstrassParameterUnit p) = algebraMap ℂ (N p c) c ∧
      χ (gaussianNormalizedOrdinate p) = ord p c := by
  apply exists_weierstrassFixedAffineMap p c hc
  · exact (den_map p (nBase p c)) ▸ localizedBase_isUnit (rad p c) (den p)
  · exact (localizedRoot_sq (rad p c) (den p)).trans (rad_map p c (nBase p c))

private def normAlg (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    B p →ₐ[ℂ] N p c :=
  (norm_exists p c hc).exists.choose

private theorem normAlg_coords (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    (∀ i : Fin 4, normAlg p c hc (openBase p (MvPolynomial.X i.castSucc)) = nBase p c (Xs i)) ∧
      normAlg p c hc (weierstrassParameterUnit p) = algebraMap ℂ (N p c) c ∧
      normAlg p c hc (gaussianNormalizedOrdinate p) = ord p c :=
  (norm_exists p c hc).exists.choose_spec

private def fixedFibreLift {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
    (u : R) (c : ℂ) (f : R →ₐ[ℂ] T) (h : f u = algebraMap ℂ T c) : FibreRing u c →ₐ[ℂ] T :=
  Ideal.Quotient.liftₐ (equationIdeal u c) f (by
    change equationIdeal u c ≤ RingHom.ker f.toRingHom
    rw [equationIdeal,Ideal.span_singleton_le_iff_mem]
    change f (u - algebraMap ℂ R c) = 0
    rw [map_sub,h,f.commutes,sub_self])

def gaussianFixedWeierstrassToNormalized (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) :
    G p c →ₐ[ℂ] N p c :=
  fixedFibreLift (weierstrassParameterUnit p : B p) c (normAlg p c hc) (normAlg_coords p c hc).2.1

set_option maxHeartbeats 4200000 in
def gaussianFixedNormalizedEquiv (p : IncidenceIndex → ℂ) (c : ℂ) (hc : c ≠ 0) : G p c ≃ₐ[ℂ] N p c := by
  let f := gaussianFixedWeierstrassToNormalized p c hc
  let g := gaussianFixedNormalizedToWeierstrass p c
  let η := normAlg p c hc
  let α := nBase p c
  let γ := gBase p c
  have hf (x : B p) : f (q p c x) = η x := rfl
  have hg (x : Base) : g (α x) = γ x :=
    localizedRootLift_base (rad p c) (den p) (gBase p c) _ (gBase_rad p c) (gBase_den p c) x
  have hgw : g (ord p c) = q p c (gaussianNormalizedOrdinate p) :=
    localizedRootLift_root (rad p c) (den p) (gBase p c) _ (gBase_rad p c) (gBase_den p c)
  have hBase : f.comp γ = α := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (gBase p c (Xs i)) = _
    rw [gBase_apply_X,hf]
    exact (normAlg_coords p c hc).1 i
  have hfg : f.comp g = AlgHom.id ℂ (N p c) := by
    apply localizedRootAlgHom_ext
    · intro x
      change f (g (α x)) = α x
      rw [hg]
      exact DFunLike.congr_fun hBase x
    · change f (g (ord p c)) = ord p c
      rw [hgw,hf]
      exact (normAlg_coords p c hc).2.2
  have hgf : g.comp f = AlgHom.id ℂ (G p c) := by
    let γq : Fin 4 → G p c := fun i => q p c (openBase p (MvPolynomial.X i.castSucc))
    let ω := q p c (gaussianNormalizedOrdinate p)
    have hUnit := (weierstrassFixedCoordinates_of_algHom p (q p c)).1
    have hSquare := (weierstrassFixedCoordinates_of_algHom p (q p c)).2
    rw [gaussianFixedWeierstrassSpecialization_parameter] at hSquare
    obtain ⟨ρ,_,hUnique⟩ := exists_weierstrassFixedAffineMap p c hc γq ω hUnit hSquare
    have hq : q p c = ρ := hUnique _ ⟨fun _ => rfl,gaussianFixedWeierstrassSpecialization_parameter p c,rfl⟩
    have hG : (g.comp f).comp (q p c) = ρ := by
      apply hUnique
      refine ⟨fun i => ?_,?_,?_⟩
      · change g (f (q p c (openBase p (MvPolynomial.X i.castSucc)))) = γq i
        rw [hf,(normAlg_coords p c hc).1 i,hg]
        exact gBase_apply_X p c i
      · change g (f (q p c (weierstrassParameterUnit p))) = _
        rw [hf,(normAlg_coords p c hc).2.1,g.commutes]
      · change g (f (q p c (gaussianNormalizedOrdinate p))) = ω
        rw [hf,(normAlg_coords p c hc).2.2,hgw]
    apply AlgHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (hG.trans hq.symm) y
  exact AlgEquiv.ofAlgHom f g hfg hgf

#print axioms gaussianFixedWeierstrassToNormalized
#print axioms gaussianFixedNormalizedToWeierstrass
#print axioms gaussianFixedNormalizedEquiv

end
end MumfordUpstream.GaussianWeierstrassScheme
