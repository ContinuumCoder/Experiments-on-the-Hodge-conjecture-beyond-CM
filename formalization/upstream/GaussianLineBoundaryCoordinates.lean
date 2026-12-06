import MumfordUpstream.CubicRelativeToricChartAlgebra
import MumfordUpstream.EtaleHypersurfaceCoordinateRestriction
import MumfordUpstream.LocalHypersurfaceRestriction
import MumfordUpstream.AffinePolynomialLineChart

/-! Exact étale polynomial coordinates on the toric hypersurface over a principal parameter line. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory MvPolynomial Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {R : Type} [CommRing R]
private abbrev P (R : Type) [CommRing R] := MvPolynomial (Fin 5) R
private abbrev van (y : Fin 5 → ℂ) := ↥(vanishingCoordinates y)
abbrev boundaryChartVariable (n : ℕ) (y : Fin 5 → ℂ) := {i : Fin n ⊕ Option (van y) // i ≠ .inr none}

private def boundaryIndex (n : ℕ) (y : Fin 5 → ℂ) (i : van y) : boundaryChartVariable n y := ⟨.inr (some i),by simp⟩

private theorem boundaryIndex_injective (n : ℕ) (y : Fin 5 → ℂ) :
    Function.Injective (boundaryIndex n y) := by
  intro i j h
  exact Option.some.inj (Sum.inr.inj (congrArg Subtype.val h))

private abbrev Q (g : P R) := hypersurfaceRing g
private abbrev m (g : P R) := Ideal.Quotient.mk (Ideal.span {g})
private abbrev sp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) := Spec.map (CommRingCat.ofHom f)

/-- The transverse point certificate gives an affine open of the hypersurface
with étale polynomial coordinates over the base ring. -/
theorem exists_relativeEtaleBoundaryChart (g : P R) (y : Fin 5 → ℂ) (e : R →+* ℂ)
    (χ : Q g →+* ℂ) (hχ : χ.comp (m g) = (eval y).comp (MvPolynomial.map e))
    (h : RelativeEtaleBoundaryCoordinates e y g) :
    ∃ (n : ℕ) (V : Type) (_ : CommRing V) (j : Q g →+* V)
      (v : MvPolynomial (boundaryChartVariable n y) R →+* V) (z : V →+* ℂ),
      IsOpenImmersion (sp j) ∧ v.Etale ∧ z.comp j = χ ∧
      (∀ c : R, v (C c) = j (m g (C c))) ∧
      ∃ axis : van y → boundaryChartVariable n y, Function.Injective axis ∧
        ∀ i : van y, v (X (axis i)) = j (m g (X i.val)) := by
  classical
  obtain ⟨i,_,f,n,φ,η,hEt,hBase,hG,hAxis,hPoint⟩ := h
  let a := pderiv i g
  let B := Localization.Away a
  let D := Localization.Away f
  let gB := algebraMap (P R) B g
  let gD := algebraMap (P R) D g
  let I := Ideal.span {gD}
  let V := D ⧸ I
  have hG' : gD = algebraMap B D gB := (IsScalarTower.algebraMap_apply (P R) B D g)
  let j₁ := quotientLocalizationMap a g
  let I' : Ideal D := Ideal.span {algebraMap B D gB}
  let F : I' = I := (congrArg (fun r : D => Ideal.span {r}) hG').symm
  let eQ : (D ⧸ I') ≃+* V := Ideal.quotEquivOfEq F
  let j₂ : (B ⧸ Ideal.span {gB}) →+* V := eQ.toRingHom.comp (quotientLocalizationMap f gB)
  have hj₂ (w : B) : j₂ (Ideal.Quotient.mk _ w) = Ideal.Quotient.mk I (algebraMap B D w) := by
    rfl
  let j := j₂.comp j₁
  have hj (p : P R) : j (m g p) = Ideal.Quotient.mk I (algebraMap (P R) D p) := by
    change j₂ (Ideal.Quotient.mk _ (algebraMap (P R) B p)) = _
    rw [hj₂,IsScalarTower.algebraMap_apply (P R) B D]
  have hJ₁ : IsOpenImmersion (sp j₁) := quotientLocalizationMap_openImmersion a g
  have hJ₂ : IsOpenImmersion (sp (R := B ⧸ Ideal.span {gB}) (S := V) j₂) := by
    let : IsOpenImmersion (sp (quotientLocalizationMap f gB)) := quotientLocalizationMap_openImmersion f gB
    let E := RingEquiv.toCommRingCatIso (R := D ⧸ I') (S := V) eQ
    let p : CommRingCat.of (B ⧸ Ideal.span {gB}) ⟶ CommRingCat.of (D ⧸ I') :=
      CommRingCat.ofHom (quotientLocalizationMap f gB)
    have hc : (CommRingCat.ofHom j₂ : CommRingCat.of (B ⧸ Ideal.span {gB}) ⟶ CommRingCat.of V) = p ≫ E.hom := rfl
    have hs : sp (R := B ⧸ Ideal.span {gB}) (S := V) j₂ = Spec.map E.hom ≫ Spec.map p :=
      (congrArg Spec.map hc).trans (Spec.map_comp p E.hom)
    rw [hs]
    exact (inferInstance : IsOpenImmersion (Spec.map E.hom ≫ Spec.map p))
  let : IsOpenImmersion (sp j₁) := hJ₁
  let : IsOpenImmersion (sp (R := B ⧸ Ideal.span {gB}) (S := V) j₂) := hJ₂
  have hJ : IsOpenImmersion (sp (R := Q g) (S := V) j) := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := Q g) (S := V) (j₂.comp j₁)))
    rw [CommRingCat.ofHom_comp,Spec.map_comp]
    infer_instance
  let k := (eval y).comp (MvPolynomial.map e)
  let K := RingHom.ker k
  let : K.IsPrime := RingHom.ker_isPrime _
  let E := Ideal.ResidueField.lift K k le_rfl (fun p hp => isUnit_iff_ne_zero.mpr hp)
  let μ := E.comp η
  have hμ (p : P R) : μ (algebraMap (P R) D p) = k p := by
    change E (η (algebraMap (P R) D p)) = _
    rw [hPoint]
    exact Ideal.ResidueField.lift_algebraMap _ _ _ _ _
  have hμg : μ gD = 0 := by
    rw [hμ]
    change ((eval y).comp (MvPolynomial.map e)) g = 0
    rw [← hχ]
    have hq : m g g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [RingHom.comp_apply,hq,map_zero]
  let z : V →+* ℂ := Ideal.Quotient.lift I μ (by
    change I ≤ RingHom.ker μ
    change Ideal.span {gD} ≤ RingHom.ker μ
    rw [Ideal.span_singleton_le_iff_mem]
    exact RingHom.mem_ker.mpr hμg)
  have hz : z.comp j = χ := by
    apply RingHom.ext
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change z (j (m g p)) = _
    rw [hj]
    exact (hμ p).trans (RingHom.congr_fun hχ p).symm
  obtain ⟨u,hu,huRead⟩ := exists_etaleHypersurface_coordinateRestriction φ hEt hBase
    (.inr none) gD hG
  -- The two subtypes differ only by the singleton-membership convention.
  let r : boundaryChartVariable n y ≃ {j : Fin n ⊕ Option (van y) // j ∉ ({.inr none} : Finset _)} :=
    Equiv.subtypeEquivRight fun _ => Finset.notMem_singleton.symm
  let r' := MvPolynomial.renameEquiv R r
  let v := u.toRingHom.comp r'.toRingHom
  have hr : r'.toRingHom.Etale := RingHom.Etale.of_bijective r'.bijective
  have hv : v.Etale := RingHom.Etale.stableUnderComposition _ _ hr hu
  have hvC (b : R) : v (C b) = j (m g (C b)) := by
    rw [RingHom.comp_apply]
    change u ((renameEquiv R r) (C b)) = _
    rw [renameEquiv_apply,rename_C]
    exact (u.commutes b).trans ((hj (C b)).symm)
  refine ⟨n,V,inferInstance,j,v,z,hJ,hv,hz,hvC,boundaryIndex n y,boundaryIndex_injective n y,?_⟩
  intro b
  change u (r' (X (boundaryIndex n y b))) = _
  rw [renameEquiv_apply,rename_X,huRead]
  change Ideal.Quotient.mk I (φ (X (.inr (some b)))) = _
  rw [hAxis b,hj]

variable (d : Polynomial ℂ)
private abbrev L := Localization.Away d

/-- The absolute coordinates of the relative affine chart retain the
distinguished parameter variable of the principal line. -/
theorem exists_polynomialLineBoundaryChart (g : P (L d)) (y : Fin 5 → ℂ) (e : L d →+* ℂ)
    (χ : Q g →+* ℂ) (hχ : χ.comp (m g) = (eval y).comp (MvPolynomial.map e))
    (h : RelativeEtaleBoundaryCoordinates e y g) :
    ∃ (n : ℕ) (V : Type) (_ : CommRing V) (j : Q g →+* V)
      (v : MvPolynomial (boundaryChartVariable n y ⊕ Unit) ℂ →+* V) (z : V →+* ℂ),
      IsOpenImmersion (sp j) ∧ v.Etale ∧ z.comp j = χ ∧
      (∀ c : ℂ, v (C c) = j (m g (C (algebraMap ℂ (L d) c)))) ∧
      v (X (.inr ())) = j (m g (C (algebraMap (Polynomial ℂ) (L d) Polynomial.X))) ∧
      ∃ axis : van y → boundaryChartVariable n y, Function.Injective axis ∧
        ∀ i : van y, v (X (.inl (axis i))) = j (m g (X i.val)) := by
  obtain ⟨n,V,hV,j,u,z,hJ,hu,hz,hC,axis,hAxis,hRead⟩ := exists_relativeEtaleBoundaryChart g y e χ hχ h
  let p := polynomialLineCoordinateMap (boundaryChartVariable n y) d
  let v := u.comp p
  have hv := RingHom.Etale.stableUnderComposition _ _ (polynomialLineCoordinateMap_etale _ d) hu
  refine ⟨n,V,hV,j,v,z,hJ,hv,hz,?_,?_,axis,hAxis,?_⟩
  · intro c
    exact (congrArg u (polynomialLineCoordinateMap_C _ d c)).trans (hC _)
  · exact (congrArg u (polynomialLineCoordinateMap_X_parameter _ d)).trans (hC _)
  · intro i
    exact (congrArg u (polynomialLineCoordinateMap_X_left _ d (axis i))).trans (hRead i)

#print axioms exists_polynomialLineBoundaryChart

end
end MumfordUpstream.CubicAmbientTopology
