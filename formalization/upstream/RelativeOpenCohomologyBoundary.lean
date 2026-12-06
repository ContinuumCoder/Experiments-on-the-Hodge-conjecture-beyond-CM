import MumfordUpstream.RelativeOpenDeRhamCone
import MumfordUpstream.RelativeConeBoundarySign
import OAI.AlgebraicTopology.Duality.Poincare.ConnectingRepresentatives

/-! The positive inclusion into the continuous restriction cone
computes the actual open-pair connecting map. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory TopologicalSpace
open CochainComplex CochainComplex.mappingCone
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.DeRham.Comparison
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.ConnectingRepresentatives
open OAI.Algebra.Homology.CoconeShortExactNaturality.CochainComplex.mappingCocone
open OAI.Algebra.Homology.LinearDualNaturality.CategoryTheory.ShortComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

private abbrev C := ModuleCat.{0} ℂ
private abbrev coeff := ModuleCat.of ℂ ℂ
private abbrev emb := ComplexShape.embeddingUpNat

private def extendCocycle (K : CochainComplex C ℕ) (n : ℕ)
    (x : Representatives.cochainCocycles K n) :
    LinearMap.ker (((K.extend emb).sc (n : ℤ)).g.hom) :=
  ((K.extend emb).sc (n : ℤ)).moduleCatCyclesIso.hom
    ((K.extendCyclesIso emb (j := n) (j' := (n : ℤ)) rfl).inv
      ((K.sc n).moduleCatCyclesIso.inv x))

private theorem extendCocycle_val (K : CochainComplex C ℕ) (n : ℕ)
    (x : Representatives.cochainCocycles K n) :
    (extendCocycle K n x).val = (K.extendXIso emb (i := n) (i' := (n : ℤ)) rfl).inv x.val := by
  let e := (K.extendCyclesIso emb (j := n) (j' := (n : ℤ)) rfl)
  let q := (K.extendXIso emb (i := n) (i' := (n : ℤ)) rfl)
  let c := (K.sc n).moduleCatCyclesIso.inv x
  have h₁ := ConcreteCategory.congr_hom
    (((K.extend emb).sc (n : ℤ)).moduleCatCyclesIso_inv_iCycles) (extendCocycle K n x)
  change (K.extend emb).iCycles (n : ℤ)
    (((K.extend emb).sc (n : ℤ)).moduleCatCyclesIso.inv
      (((K.extend emb).sc (n : ℤ)).moduleCatCyclesIso.hom (e.inv c))) =
    (extendCocycle K n x).val at h₁
  rw [Iso.hom_inv_id_apply] at h₁
  have h₂ := ConcreteCategory.congr_hom
    (K.extendCyclesIso_inv_iCycles emb (j := n) (j' := (n : ℤ)) rfl) c
  change (K.extend emb).iCycles (n : ℤ) (e.inv c) = q.inv (K.iCycles n c) at h₂
  have h₃ := ConcreteCategory.congr_hom ((K.sc n).moduleCatCyclesIso_inv_iCycles) x
  change K.iCycles n c = x.val at h₃
  exact h₁.symm.trans (h₂.trans (congrArg q.inv h₃))

private theorem extendCocycle_class (K : CochainComplex C ℕ) (n : ℕ)
    (x : Representatives.cochainCocycles K n) :
    (K.extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl).inv
      (Representatives.cochainClass K n x) =
    moduleCatHomologyClass ((K.extend emb).sc (n : ℤ)) (extendCocycle K n x) := by
  let e := (K.extendCyclesIso emb (j := n) (j' := (n : ℤ)) rfl)
  let q := (K.extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl)
  let c := (K.sc n).moduleCatCyclesIso.inv x
  have h := ConcreteCategory.congr_hom
    (K.homologyπ_extendHomologyIso_inv emb (j := n) (j' := (n : ℤ)) rfl) c
  change q.inv (K.homologyπ n c) = (K.extend emb).homologyπ (n : ℤ) (e.inv c) at h
  rw [Representatives.cochainClass_eq_homologyπ]
  refine h.trans ?_
  have h' := ConcreteCategory.congr_hom
    (((K.extend emb).sc (n : ℤ)).moduleCatCyclesIso_inv_π) (extendCocycle K n x)
  change (K.extend emb).homologyπ (n : ℤ)
      (((K.extend emb).sc (n : ℤ)).moduleCatCyclesIso.inv
        (((K.extend emb).sc (n : ℤ)).moduleCatCyclesIso.hom (e.inv c))) =
    moduleCatHomologyClass ((K.extend emb).sc (n : ℤ)) (extendCocycle K n x) at h'
  rw [Iso.hom_inv_id_apply] at h'
  exact h'

variable {E : Type} [NormedAddCommGroup E]

private abbrev openRelativeSequence (U O : Opens E) :=
  RelativeOpenKernel.relativeOpenCochainSequence (TopCat.of E) coeff O U

private theorem extend_map_apply {K L : CochainComplex C ℕ} (f : K ⟶ L) (n : ℕ) (x : K.X n) :
    (HomologicalComplex.extendMap f emb).f (n : ℤ)
      ((K.extendXIso emb (i := n) (i' := (n : ℤ)) rfl).inv x) =
    (L.extendXIso emb (i := n) (i' := (n : ℤ)) rfl).inv (f.f n x) := by
  rw [HomologicalComplex.extendMap_f f emb (i := n) (i' := (n : ℤ)) rfl]
  simp only [CategoryTheory.comp_apply, Iso.inv_hom_id_apply]

private theorem extend_d_apply (K : CochainComplex C ℕ) (n : ℕ) (x : K.X n) :
    (K.extend emb).d (n : ℤ) ((n + 1 : ℕ) : ℤ)
      ((K.extendXIso emb (i := n) (i' := (n : ℤ)) rfl).inv x) =
    (K.extendXIso emb (i := n + 1) (i' := ((n + 1 : ℕ) : ℤ)) rfl).inv (K.d n (n+1) x) := by
  rw [K.extend_d_eq emb (i := n) (j := n + 1) (i' := (n : ℤ)) (j' := ((n+1 : ℕ) : ℤ)) rfl rfl]
  simp only [CategoryTheory.comp_apply, Iso.inv_hom_id_apply]

/-- The degree-wise relative cone identification agrees with the
native connecting homomorphism of the actual open pair. -/
theorem nativeConnecting_eq_positiveConeClass (U O : Opens E) (n : ℕ)
    (c : Representatives.cochainCocycles (openRelativeSequence U O).X₃ n) :
    let S := openRelativeSequence U O
    let T := nativeRelativeSequence U O
    let hS := RelativeOpenKernel.relativeOpenCochainSequence_shortExact (TopCat.of E) coeff O U
    (shortExactHomologyIsoCone T (nativeRelativeSequence_shortExact U O)
        (n : ℤ) ((n : ℤ) + 1) (by omega)).hom
      ((S.X₁.extendHomologyIso emb (j := n+1) (j' := ((n+1 : ℕ) : ℤ)) rfl).inv
        (hS.δ n (n + 1) rfl (Representatives.cochainClass S.X₃ n c))) =
      HomologicalComplex.homologyMap (inr T.g) (n : ℤ)
        ((S.X₃.extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl).inv
          (Representatives.cochainClass S.X₃ n c)) := by
  intro S T hS
  obtain ⟨b,a,hb,ha,hδ⟩ := cohomologyConnecting_representatives_exist S hS n c
  rw [hδ, extendCocycle_class, extendCocycle_class]
  let b' := (S.X₂.extendXIso emb (i := n) (i' := (n : ℤ)) rfl).inv b
  have hb' : T.g.f (n : ℤ) b' = (extendCocycle S.X₃ n c).val := by
    change (HomologicalComplex.extendMap S.g emb).f (n : ℤ) b' = _
    rw [extend_map_apply S.g n b, extendCocycle_val, hb]
  have ha' : T.f.f ((n : ℤ) + 1) (extendCocycle S.X₁ (n+1) a).val =
      T.X₂.d (n : ℤ) ((n : ℤ) + 1) b' := by
    change (HomologicalComplex.extendMap S.f emb).f ((n+1 : ℕ) : ℤ)
      (extendCocycle S.X₁ (n+1) a).val =
        (S.X₂.extend emb).d (n : ℤ) ((n+1 : ℕ) : ℤ) b'
    rw [extendCocycle_val, extend_map_apply, extend_d_apply S.X₂ n b, ha]
  exact positiveRelativeConeClass_eq_complementInclusion T _ _ _ b' _ hb' ha'

#print axioms nativeConnecting_eq_positiveConeClass

private def extendedConeBoundary {F G : CochainComplex C ℕ} (r : F ⟶ G) (n : ℕ) :
    G.homology n ⟶ (mappingCone (HomologicalComplex.extendMap r emb)).homology (n : ℤ) :=
  (G.extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl).inv ≫
    HomologicalComplex.homologyMap (inr (HomologicalComplex.extendMap r emb)) (n : ℤ)

private theorem extendedConeBoundary_natural {F G F' G' : CochainComplex C ℕ}
    (r : F ⟶ G) (r' : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G') (h : r ≫ b = a ≫ r')
    (n : ℕ) :
    let h' : HomologicalComplex.extendMap r emb ≫ HomologicalComplex.extendMap b emb =
        HomologicalComplex.extendMap a emb ≫ HomologicalComplex.extendMap r' emb := by
      let F := emb.extendFunctor C
      change F.map r ≫ F.map b = F.map a ≫ F.map r'
      simp only [← Functor.map_comp, h]
    extendedConeBoundary r n ≫ HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.map _ _ (HomologicalComplex.extendMap a emb)
        (HomologicalComplex.extendMap b emb) h') (n : ℤ) =
      HomologicalComplex.homologyMap b n ≫ extendedConeBoundary r' n := by
  intro h'
  let rℤ := HomologicalComplex.extendMap r emb
  let r'ℤ := HomologicalComplex.extendMap r' emb
  let aℤ := HomologicalComplex.extendMap a emb
  let bℤ := HomologicalComplex.extendMap b emb
  let k := CochainComplex.mappingCone.map rℤ r'ℤ aℤ bℤ h'
  have hInr : inr rℤ ≫ k = bℤ ≫ inr r'ℤ :=
    (CochainComplex.mappingCone.triangleMap rℤ r'ℤ aℤ bℤ h').comm₂
  let e := G.extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl
  let e' := G'.extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl
  have hIso : e.inv ≫ HomologicalComplex.homologyMap bℤ (n : ℤ) =
      HomologicalComplex.homologyMap b n ≫ e'.inv := by
    have hNat : HomologicalComplex.homologyMap bℤ (n : ℤ) ≫ e'.hom =
        e.hom ≫ HomologicalComplex.homologyMap b n :=
      HomologicalComplex.extendHomologyIso_hom_naturality b emb (j := n) (j' := (n : ℤ)) rfl
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc, hNat]
    simp
  change (e.inv ≫ HomologicalComplex.homologyMap (inr rℤ) (n : ℤ)) ≫
      HomologicalComplex.homologyMap k (n : ℤ) =
    HomologicalComplex.homologyMap b n ≫ (e'.inv ≫ HomologicalComplex.homologyMap (inr r'ℤ) (n : ℤ))
  rw [Category.assoc, ← HomologicalComplex.homologyMap_comp, hInr,
    HomologicalComplex.homologyMap_comp, ← Category.assoc, hIso, Category.assoc]

variable [NormedSpace ℝ E]

/-- The inclusion of a complement class into the supported de Rham
cone, represented there by the right-hand cone summand. -/
def deRhamConeBoundary (U O : Opens E) (n : ℕ) :
    (OpenDeRham.openManifoldDeRhamComplex E (U ⊓ O)).homology n ⟶
      (deRhamCone U O).homology (n : ℤ) :=
  extendedConeBoundary (OpenDeRham.openManifoldDeRhamRestrict E (inf_le_left : U ⊓ O ≤ U)) n

/-- The corresponding inclusion on the actual smooth singular
cochain complexes. -/
def smoothConeBoundary (U O : Opens E) (n : ℕ) :
    (ManifoldSmooth.manifoldSmoothCochains E coeff ↥(U ⊓ O)).homology n ⟶
      (smoothCone U O).homology (n : ℤ) :=
  extendedConeBoundary
    (ManifoldSmoothPresheaf.manifoldSmoothOpenRestriction E E coeff
      (homOfLE (inf_le_left : U ⊓ O ≤ U))) n

/-- The corresponding inclusion on the actual continuous singular
cochain complexes. -/
def singularConeBoundary (U O : Opens E) (n : ℕ) :
    (openRelativeSequence U O).X₃.homology n ⟶ (singularCone U O).homology (n : ℤ) :=
  extendedConeBoundary (openRelativeSequence U O).g n

/-- Integration sends the de Rham cone boundary to the smooth
singular cone boundary, with the same positive sign. -/
theorem deRhamConeBoundary_integrate (U O : Opens E) (n : ℕ) :
    deRhamConeBoundary U O n ≫ HomologicalComplex.homologyMap (integrate U O) (n : ℤ) =
      ManifoldOpenIntegration.manifoldOpenIntegrationCohomology E (U ⊓ O) n ≫
        smoothConeBoundary U O n :=
  extendedConeBoundary_natural _ _ _ _
    (ManifoldOpenIntegration.manifoldOpenIntegration_restrict E (M := E)
      (inf_le_left : U ⊓ O ≤ U)) n

/-- The same compatibility holds for the actual restriction from
continuous to smooth singular cochains. -/
theorem singularConeBoundary_restrictToSmooth (U O : Opens E) (n : ℕ) :
    singularConeBoundary U O n ≫ HomologicalComplex.homologyMap (restrictToSmooth U O) (n : ℤ) =
      HomologicalComplex.homologyMap
        (ManifoldSmooth.manifoldSmoothCochainRestriction E coeff ↥(U ⊓ O)) n ≫
        smoothConeBoundary U O n :=
  extendedConeBoundary_natural _ _ _ _
    ((ManifoldSmoothPresheaf.manifoldSmoothRestrictionNatTrans E E coeff).naturality
      (homOfLE (inf_le_left : U ⊓ O ≤ U)).op) n

#print axioms deRhamConeBoundary_integrate
#print axioms singularConeBoundary_restrictToSmooth

/-- The native connecting morphism with the complement represented by
the actual intersection open. -/
def nativeOpenConnecting (U O : Opens E) (n : ℕ) :
    (openRelativeSequence U O).X₃.homology n ⟶ (openRelativeSequence U O).X₁.homology (n + 1) :=
  (RelativeOpenKernel.relativeOpenCochainSequence_shortExact (TopCat.of E) coeff O U).δ n (n+1) rfl

/-- Relative degree n+1, represented in degree n of the actual
continuous restriction cone. -/
def nativeRelativeToSingularConeIso (U O : Opens E) (n : ℕ) :
    (openRelativeSequence U O).X₁.homology (n + 1) ≅ (singularCone U O).homology (n : ℤ) :=
  ((openRelativeSequence U O).X₁.extendHomologyIso emb
    (j := n + 1) (j' := (n : ℤ) + 1) (by
      change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1
      omega)).symm ≪≫
      shortExactHomologyIsoCone (nativeRelativeSequence U O) (nativeRelativeSequence_shortExact U O)
        (n : ℤ) ((n : ℤ) + 1) (by omega)

omit [NormedSpace ℝ E] in
theorem nativeOpenConnecting_toCone (U O : Opens E) (n : ℕ) :
    nativeOpenConnecting U O n ≫ (nativeRelativeToSingularConeIso U O n).hom =
      singularConeBoundary U O n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := Representatives.cochainClass_surjective (openRelativeSequence U O).X₃ n x
  let S := openRelativeSequence U O
  let T := nativeRelativeSequence U O
  change (shortExactHomologyIsoCone T (nativeRelativeSequence_shortExact U O)
      (n : ℤ) ((n : ℤ) + 1) (by omega)).hom
    ((S.X₁.extendHomologyIso emb (j := n+1) (j' := (n : ℤ) + 1) (by
      change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1
      omega)).inv
        (nativeOpenConnecting U O n (Representatives.cochainClass S.X₃ n c))) =
    HomologicalComplex.homologyMap (inr T.g) (n : ℤ)
      ((S.X₃.extendHomologyIso emb (j := n) (j' := (n : ℤ)) rfl).inv
        (Representatives.cochainClass S.X₃ n c))
  exact nativeConnecting_eq_positiveConeClass U O n c

#print axioms nativeOpenConnecting_toCone

omit [NormedSpace ℝ E] in
/-- Flattening the complement to its intersection with the ambient
open preserves the native connecting map, with the relative group fixed. -/
theorem nativeOpenConnecting_pullbackIntersection (U O : Opens E) (n : ℕ) :
    HomologicalComplex.homologyMap
        (RelativeOpenSupport.relativeOpenIntersectionCochainsIso (TopCat.of E) coeff O U).hom n ≫
      nativeOpenConnecting U O n =
    RelativeSequence.relativeCohomologyConnecting coeff (TopCat.of U)
      (RelativeOpenSupport.relativeOpenSubspace (X := TopCat.of E) (O : Set E) U) n := by
  let A := RelativeOpenSupport.relativeOpenSubspace (X := TopCat.of E) (O : Set E) U
  let e := RelativeOpenKernel.relativeOpenCochainSequenceIso (TopCat.of E) coeff O U
  have h := HomologicalComplex.HomologySequence.δ_naturality e.hom
    (RelativeSequence.relativeCochainSequence_shortExact coeff (TopCat.of U) A)
    (RelativeOpenKernel.relativeOpenCochainSequence_shortExact (TopCat.of E) coeff O U)
    n (n + 1) rfl
  change RelativeSequence.relativeCohomologyConnecting coeff (TopCat.of U) A n ≫
      HomologicalComplex.homologyMap (𝟙 _) (n + 1) =
    HomologicalComplex.homologyMap
      (RelativeOpenSupport.relativeOpenIntersectionCochainsIso (TopCat.of E) coeff O U).hom n ≫
    nativeOpenConnecting U O n at h
  rw [HomologicalComplex.homologyMap_id, Category.comp_id] at h
  exact h.symm

#print axioms nativeOpenConnecting_pullbackIntersection

variable [FiniteDimensional ℝ E]

/-- Integration on the complement followed by the inverse of ordinary
singular restriction to smooth simplices. -/
def complementDeRhamBettiIso (U O : Opens E) (n : ℕ) :
    (OpenDeRham.openManifoldDeRhamComplex E (U ⊓ O)).homology n ≅
      (openRelativeSequence U O).X₃.homology n :=
  Euclidean.euclideanOpenIntegrationCohomologyIso E (U ⊓ O) n ≪≫
    (GlobalSmoothComparison.manifoldSmoothCohomologyIso E ↥(U ⊓ O) n).symm

/-- Relative Betti comparison in the grading used by connecting maps. -/
def deRhamConeConnectingComparisonIso (U O : Opens E) (n : ℕ) :
    (deRhamCone U O).homology (n : ℤ) ≅ (openRelativeSequence U O).X₁.homology (n+1) := by
  let : QuasiIso (integrate U O) := integrate_quasiIso U O
  let : QuasiIso (restrictToSmooth U O) := restrictToSmooth_quasiIso U O
  exact isoOfQuasiIsoAt (integrate U O) _ ≪≫ (isoOfQuasiIsoAt (restrictToSmooth U O) _).symm ≪≫
    (nativeRelativeToSingularConeIso U O n).symm

/-- The supported de Rham comparison carries the actual inclusion
of a complement class to the exact native relative connecting map. -/
theorem deRhamConeBoundary_nativeConnecting (U O : Opens E) (n : ℕ) :
    deRhamConeBoundary U O n ≫ (deRhamConeConnectingComparisonIso U O n).hom =
      (complementDeRhamBettiIso U O n).hom ≫ nativeOpenConnecting U O n := by
  let I : (OpenDeRham.openManifoldDeRhamComplex E (U ⊓ O)).homology n ⟶
      (ManifoldSmooth.manifoldSmoothCochains E coeff ↥(U ⊓ O)).homology n :=
    ManifoldOpenIntegration.manifoldOpenIntegrationCohomology E (U ⊓ O) n
  let e : (openRelativeSequence U O).X₃.homology n ≅
      (ManifoldSmooth.manifoldSmoothCochains E coeff ↥(U ⊓ O)).homology n :=
    GlobalSmoothComparison.manifoldSmoothCohomologyIso E ↥(U ⊓ O) n
  let : QuasiIso (restrictToSmooth U O) := restrictToSmooth_quasiIso U O
  let s := isoOfQuasiIsoAt (restrictToSmooth U O) (n : ℤ)
  let t := nativeRelativeToSingularConeIso U O n
  have hSmooth : smoothConeBoundary U O n ≫ s.inv = e.inv ≫ singularConeBoundary U O n := by
    apply (cancel_mono s.hom).mp
    have h := singularConeBoundary_restrictToSmooth U O n
    change singularConeBoundary U O n ≫ s.hom = e.hom ≫ smoothConeBoundary U O n at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  change deRhamConeBoundary U O n ≫
      (HomologicalComplex.homologyMap (integrate U O) (n : ℤ) ≫ s.inv ≫ t.inv) =
    (I ≫ e.inv) ≫ nativeOpenConnecting U O n
  calc
    _ = I ≫ smoothConeBoundary U O n ≫ s.inv ≫ t.inv := by
      rw [← Category.assoc, deRhamConeBoundary_integrate, Category.assoc]
    _ = (I ≫ e.inv) ≫ (singularConeBoundary U O n ≫ t.inv) := by
      simp only [Category.assoc, ← Category.assoc (smoothConeBoundary U O n), hSmooth]
    _ = _ := by
      have h : nativeOpenConnecting U O n ≫ t.hom = singularConeBoundary U O n :=
        nativeOpenConnecting_toCone U O n
      rw [← h]
      simp

#print axioms deRhamConeBoundary_nativeConnecting

end
end MumfordUpstream.RelativeOpenDeRhamCone
