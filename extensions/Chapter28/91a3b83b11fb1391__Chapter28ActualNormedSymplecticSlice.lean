import CannasHarness.NativeEquivariantSlice
import CannasHarness.Chapter27ActualInvariantPositiveMetric
import CannasHarness.Chapter28CanonicalOrbitCotangentFiber
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped Topology
namespace CannasHarness.Chapter28ActualNormedSymplecticSlice
open CannasHarness.NativeEquivariantSlice
open CannasHarness.Smooth.Ch27InvariantMetric
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber

section Coordinates
variable {E V : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
variable (e : E ≃ₗ[ℝ] V) (B : BilinForm ℝ E)

/-- Only the auxiliary model receives Euclidean coordinates. The
original subspaces and original form are untouched. -/
def auxiliarySliceForm : BilinForm ℝ V :=
  B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap

theorem auxiliarySliceForm_apply (x y : V) :
    auxiliarySliceForm e B x y=B (e.symm x) (e.symm y) := rfl

theorem auxiliarySliceForm_nondegenerate (hn : B.Nondegenerate) :
    (auxiliarySliceForm e B).Nondegenerate := by
  constructor
  · intro x hx
    have h : e.symm x=0 := hn.1 _ (fun y↦by
      have hy := hx (e y)
      change B (e.symm x) (e.symm (e y))=0 at hy
      rwa [e.symm_apply_apply] at hy)
    exact e.symm.map_eq_zero_iff.mp h
  · intro x hx
    have h : e.symm x=0 := hn.2 _ (fun y↦by
      have hy := hx (e y)
      change B (e.symm (e y)) (e.symm x)=0 at hy
      rwa [e.symm_apply_apply] at hy)
    exact e.symm.map_eq_zero_iff.mp h

/-- Transport the TRUE orthogonal under the exact auxiliary pairing. -/
theorem auxiliarySliceForm_orthogonal (Q : Submodule ℝ V) :
    ((auxiliarySliceForm e B).orthogonal Q).comap e.toLinearMap =
      B.orthogonal (Q.comap e.toLinearMap) := by
  ext x
  constructor
  · intro hx
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_
    intro y hy
    have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp
      (show e x∈(auxiliarySliceForm e B).orthogonal Q from hx)) (e y) hy
    change B (e.symm (e y)) (e.symm (e x))=0 at h
    rwa [e.symm_apply_apply,e.symm_apply_apply] at h
  · intro hx
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_
    intro y hy
    change B (e.symm y) (e.symm (e x))=0
    rw [e.symm_apply_apply]
    have h : e.symm y∈Q.comap e.toLinearMap := by
      change e (e.symm y)∈Q
      rwa [e.apply_symm_apply]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hx _ h

/-- Restriction remains nondegenerate on the actual original pulled
back slice, in both slots, with no assumption on an original norm. -/
theorem auxiliarySliceForm_restrict_nondegenerate
    (Q : Submodule ℝ V) (h : ((auxiliarySliceForm e B).restrict Q).Nondegenerate) :
    (B.restrict (Q.comap e.toLinearMap)).Nondegenerate := by
  let S := Q.comap e.toLinearMap
  let k (v : Q) : S := ⟨e.symm v.val,by change e (e.symm v.val)∈Q; rw [e.apply_symm_apply]; exact v.property⟩
  let j (x : S) : Q := ⟨e x.val,x.property⟩
  constructor
  · intro x hx
    have he : j x=0 := h.1 (j x) (fun y↦by
      change B (e.symm (e x.val)) (e.symm y.val)=0
      rw [e.symm_apply_apply]
      exact hx (k y))
    have h0 := congrArg Subtype.val he
    change e x.val=0 at h0
    exact Subtype.ext (e.map_eq_zero_iff.mp h0)
  · intro x hx
    have he : j x=0 := h.2 (j x) (fun y↦by
      change B (e.symm y.val) (e.symm (e x.val))=0
      rw [e.symm_apply_apply]
      exact hx (k y))
    have h0 := congrArg Subtype.val he
    change e x.val=0 at h0
    exact Subtype.ext (e.map_eq_zero_iff.mp h0)

theorem auxiliarySubmodule_comap_disjoint {A C : Submodule ℝ V} (hAC : Disjoint A C) :
    Disjoint (A.comap e.toLinearMap) (C.comap e.toLinearMap) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hC
  exact e.map_eq_zero_iff.mp (Submodule.disjoint_def.mp hAC (e x) hx hC)

end Coordinates

section Choose
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
variable (R : G →* (E ≃L[ℝ] E)) (hR : Continuous (fun g : G↦(R g).toContinuousLinearMap))
  (B : BilinForm ℝ E) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (U : Submodule ℝ E) (hU : U ≤ B.orthogonal U)
  (hB : ∀ (g : G)(x y : E),B (R g x) (R g y)=B x y)
  (hFix : ∀ (g : G)(u : U),R g u.val=u.val)

include hR ha hn hU hB hFix in
/-- The actual compact representation fixes U pointwise. Construct
a full invariant symplectic slice, invariant isotropic transverse
subspace, and prove that the transverse complement is pointwise
fixed by the full group. No inner product on the original E and
no source change of its model/norm is an input. -/
theorem exists_actualNormedCompactSymplecticSlice :
    ∃ (W T : Submodule ℝ E),
      U ⊔ W=B.orthogonal U ∧ Disjoint U W ∧ (B.restrict W).Nondegenerate ∧
      IsCompl T (B.orthogonal U) ∧ T≤B.orthogonal T ∧ T≤B.orthogonal W ∧
      (∀ (g : G)(w : W),R g w.val∈W) ∧
      (∀ (g : G)(t : T),R g t.val=t.val) := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let e : E ≃L[ℝ] V := toEuclidean
  let e₀ := e.toLinearEquiv
  let r := euclideanRepresentation R e
  let B₀ := auxiliarySliceForm e₀ B
  let U₀ := U.comap e₀.symm.toLinearMap
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  have hR₀ := euclideanRepresentation_continuous R hR e
  have er (g : G)(x : V) : e.symm (r g x)=R g (e.symm x) := e.symm_apply_apply _
  have er' (g : G)(x : E) : r g (e x)=e (R g x) := by
    apply e.symm.injective
    exact (er g _).trans (by rw [e.symm_apply_apply,e.symm_apply_apply])
  have hB₀ (g : G)(x y : V) : B₀ (r g x) (r g y)=B₀ x y := by
    change B (e.symm (r g x)) (e.symm (r g y))=B (e.symm x) (e.symm y)
    rw [er,er,hB]
  have hU₀ : U₀≤B₀.orthogonal U₀ := by
    intro v hv
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun u hu↦
      LinearMap.BilinForm.mem_orthogonal_iff.mp (hU hv) (e.symm u) hu
  have hInv₀ (g : G)(v : V) : r g v∈U₀ ↔ v∈U₀ := by
    have he (x : E) : R g x∈U ↔ x∈U := by
      constructor
      · intro hx
        have a := hFix g ⟨R g x,hx⟩
        have eq₀ : (R g) (R g x)=(R g) x := a
        exact (congrArg (fun y : E↦y∈U) ((R g).injective eq₀)).mp hx
      · intro hx
        have eq₀ : R g x=x := hFix g ⟨x,hx⟩
        exact (congrArg (fun y : E↦y∈U) eq₀).mpr hx
    change e.symm (r g v)∈U ↔ e.symm v∈U
    rw [er]
    exact he _
  have ha₀ : B₀.IsAlt := fun x↦ha (e.symm x)
  obtain ⟨W₀,T₀,hUW₀,hDW₀,hND₀,hTC₀,hTT₀,hTW₀,hW₀,hT₀⟩ :=
    exists_equivariant_symplectic_slice r hR₀ B₀ ha₀
      (auxiliarySliceForm_nondegenerate e₀ B hn) U₀ hU₀ hB₀ hInv₀
  let W := W₀.comap e₀.toLinearMap
  let T := T₀.comap e₀.toLinearMap
  have heU : U₀.comap e₀.toLinearMap=U := by
    ext x
    change e.symm (e x)∈U ↔ x∈U
    rw [e.symm_apply_apply]
  have ortU : (B₀.orthogonal U₀).comap e₀.toLinearMap=B.orthogonal U :=
    (auxiliarySliceForm_orthogonal e₀ B U₀).trans (congrArg (B.orthogonal) heU)
  have hs (A C : Submodule ℝ V) : (A⊔C).comap e₀.toLinearMap=
      A.comap e₀.toLinearMap⊔C.comap e₀.toLinearMap := by
    have hr : e₀.toLinearMap.range=⊤ := LinearMap.range_eq_top.mpr e₀.surjective
    exact Submodule.comap_sup_of_injective e₀.injective (by rw [hr]; exact le_top)
      (by rw [hr]; exact le_top)
  have hUW : U⊔W=B.orthogonal U :=
    (congrArg (fun A : Submodule ℝ E↦A⊔W) heU).symm.trans
      ((hs U₀ W₀).symm.trans
        ((congrArg (Submodule.comap e₀.toLinearMap) hUW₀).trans ortU))
  have hDW : Disjoint U W := heU ▸ auxiliarySubmodule_comap_disjoint e₀ hDW₀
  have hTC : IsCompl T (B.orthogonal U) := by
    refine IsCompl.of_eq ?_ ?_
    · have hd := auxiliarySubmodule_comap_disjoint e₀ hTC₀.disjoint
      exact Disjoint.eq_bot (ortU ▸ hd)
    · calc
        T⊔B.orthogonal U = T⊔(B₀.orthogonal U₀).comap e₀.toLinearMap :=
          congrArg (fun A : Submodule ℝ E↦T⊔A) ortU.symm
        _ = (T₀⊔B₀.orthogonal U₀).comap e₀.toLinearMap := (hs _ _).symm
        _ = ⊤ := by rw [hTC₀.sup_eq_top,Submodule.comap_top]
  have hTT : T≤B.orthogonal T := by
    intro t ht
    exact (auxiliarySliceForm_orthogonal e₀ B T₀) ▸ (hTT₀ ht :
      t∈(B₀.orthogonal T₀).comap e₀.toLinearMap)
  have hTW : T≤B.orthogonal W := by
    intro t ht
    exact (auxiliarySliceForm_orthogonal e₀ B W₀) ▸ (hTW₀ ht :
      t∈(B₀.orthogonal W₀).comap e₀.toLinearMap)
  have hW (g : G)(w : W) : R g w.val∈W := by
    change e (R g w.val)∈W₀
    rw [←er']
    exact hW₀ g _ w.property
  have hT (g : G)(t : T) : R g t.val∈T := by
    change e (R g t.val)∈T₀
    rw [←er']
    exact hT₀ g _ t.property
  exact ⟨W,T,hUW,hDW,auxiliarySliceForm_restrict_nondegenerate e₀ B W₀ hND₀,
    hTC,hTT,hTW,hW,fun g t↦transverse_fixed_by_symplectic_operator B hn U T hTC
      (R g).toLinearEquiv (hB g) (hFix g) (hT g) t⟩

/-- Actual Bochner transverse subspace: combine the isotropic dual
and the nondegenerate slice; only the orbit itself is excluded. -/
theorem actualMarkedSymplecticSlice_isCompl
    {E : Type} [AddCommGroup E] [Module ℝ E] (B : BilinForm ℝ E)
    (U W T : Submodule ℝ E) (hUW : U⊔W=B.orthogonal U)
    (hDis : Disjoint U W) (hT : IsCompl T (B.orthogonal U)) : IsCompl U (T⊔W) := by
  have hU : U≤B.orthogonal U := hUW ▸ le_sup_left
  have hW : W≤B.orthogonal U := hUW ▸ le_sup_right
  refine IsCompl.of_eq ?_ ?_
  · apply Disjoint.eq_bot
    apply Submodule.disjoint_def.mpr
    intro x hx hxt
    obtain ⟨t,ht,w,hw,htw⟩ := Submodule.mem_sup.mp hxt
    have htK : t∈B.orthogonal U := by
      have hxK : t+w∈B.orthogonal U := htw.symm ▸ hU hx
      simpa using (B.orthogonal U).sub_mem hxK (hW hw)
    have ht0 := Submodule.disjoint_def.mp hT.disjoint t ht htK
    have hxW : x∈W := by
      have hEq : w=x := by simpa only [ht0,zero_add] using htw
      exact hEq ▸ hw
    exact Submodule.disjoint_def.mp hDis x hx hxW
  · calc
      U⊔(T⊔W)=T⊔(U⊔W) := by ac_rfl
      _=⊤ := by rw [hUW,hT.sup_eq_top]

end Choose
end CannasHarness.Chapter28ActualNormedSymplecticSlice
