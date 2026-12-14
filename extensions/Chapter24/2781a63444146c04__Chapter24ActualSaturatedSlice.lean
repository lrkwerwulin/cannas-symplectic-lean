import CannasHarness.Chapter24ActualCompactFarTransfer

/-! The SAME native subgroup action map becomes injective on the
entire group times a smaller true transverse parameter. Its literal
image is open and saturated. No quotient is constructed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSaturatedSlice

open Ch24ActualCompactFarTransfer Ch24ActualSliceComplement
open Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice

variable {C K H M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group H] [TopologicalSpace H] [CompactSpace H] [ChartedSpace C H] [IsManifold 𝓘(ℝ,C) ∞ H]
  [TopologicalSpace M] [T2Space M] [ChartedSpace K M] [IsManifold 𝓘(ℝ,K) ∞ M]
  (α : SmoothAction C H K M) (p : M)

local notation "S" => nativeActionSliceGenerator α p
local notation "V" => actualSliceComplement S
local notation "ι" => Submodule.subtypeL (actualSliceComplement S)
local notation "Φ" => nativeActionSliceMap α p ι
local notation "σ" => nativeSliceParameter p ι
local notation "U" => nativeActionSliceDomain (H := H) p ι

omit [FiniteDimensional ℝ C] [FiniteDimensional ℝ K] [CompactSpace H]
    [IsManifold 𝓘(ℝ,C) ∞ H] [T2Space M] [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- An actual fixed element acts on the same manifold by a genuine
homeomorphism, with the original inverse action. -/
def nativeActionTranslate (g : H) : M ≃ₜ M where
  toFun := α.action g
  invFun := α.action g⁻¹
  left_inv x := by rw [← α.mul,inv_mul_cancel,α.one]
  right_inv x := by rw [← α.mul,mul_inv_cancel,α.one]
  continuous_toFun := α.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := α.smooth.continuous.comp (continuous_const.prodMk continuous_id)

/-- One actual free orbit and its original compact group action suffice.
All points in the conclusion belong to the very same action map used
in the native local inverse. -/
theorem native_actionSlice_saturated_open_injective
    (hS : Injective S) (hf : ∀ g : H, α.action g p = p → g = 1) :
    ∃ (P : Set H) (B : Set V), IsOpen P ∧ (1 : H) ∈ P ∧
      IsOpen B ∧ (0 : V) ∈ B ∧ B ⊆ (nativeSliceDomain p ι : Set V) ∧
      (∀ g (v w : V), v ∈ B → w ∈ B → α.action g (σ v) = σ w → g ∈ P) ∧
      IsOpen (Φ '' (P ×ˢ B)) ∧ InjOn Φ (univ ×ˢ B) ∧
      IsOpen (Φ '' (univ ×ˢ B)) ∧ p ∈ Φ '' (univ ×ˢ B) ∧
      (∀ g : H, α.action g '' (Φ '' (univ ×ˢ B)) = Φ '' (univ ×ˢ B)) := by
  letI := nativeActionSliceProductCharts C H V
  obtain ⟨e,he,_,heΦ,_⟩ := native_free_actionSlice_localInverse α p hS
  let i : U → H × V := Subtype.val
  let I : Set (H × V) := i '' e.source
  have hI : IsOpen I := (U).isOpen.isOpenMap_subtype_val _ e.open_source
  have hIc : ((1 : H),(0 : V)) ∈ I := ⟨nativeActionSliceCenter α p,he,rfl⟩
  obtain ⟨P,B₀,hP,hP₀,hB₀,h₀,hPB⟩ := mem_nhds_prod_iff'.mp (hI.mem_nhds hIc)
  obtain ⟨W,hW,hWp,hFar⟩ :=
    exists_no_far_pair_transfer (fun z : H × M ↦ α.action z.1 z.2) α.smooth.continuous p P hP hP₀ hf
  have hB₀U : B₀ ⊆ (nativeSliceDomain p ι : Set V) := by
    intro v hv
    obtain ⟨z,_,hz⟩ := hPB (show ((1 : H),v) ∈ P ×ˢ B₀ from ⟨hP₀,hv⟩)
    have h : z.val.2 ∈ (nativeSliceDomain p ι : Set V) := z.property.2
    have hEq := congrArg (Prod.snd : H × V → V) hz
    rw [hEq] at h
    exact h
  let B := B₀ ∩ σ ⁻¹' W
  have hσ : ContinuousOn σ B₀ := (native_slice_parameter_smoothOn p ι).continuousOn.mono hB₀U
  have hB : IsOpen B := hσ.isOpen_inter_preimage hB₀ hW
  have hBz : (0 : V) ∈ B := ⟨h₀,by
    change σ 0 ∈ W
    rw [native_slice_parameter_zero]
    exact hWp⟩
  have hMap (g : H) (v w : V) (hv : v ∈ B) (hw : w ∈ B) (heq : α.action g (σ v) = σ w) :
      g ∈ P := hFar g (σ v) (σ w) hv.2 hw.2 heq
  have hPI : P ×ˢ B ⊆ I := fun z hz ↦ hPB ⟨hz.1,hz.2.1⟩
  have hLoc : InjOn Φ I := by
    rintro a ⟨u,hu,rfl⟩ b ⟨v,hv,rfl⟩ hab
    have h : e u = e v := (heΦ u hu).trans (hab.trans (heΦ v hv).symm)
    exact congrArg i (e.toPartialEquiv.injOn hu hv h)
  have hOpenBase : IsOpen (Φ '' (P ×ˢ B)) := by
    let U₀ := i ⁻¹' (P ×ˢ B)
    have hU₀ : IsOpen U₀ := (hP.prod hB).preimage continuous_subtype_val
    have hU₁ : U₀ ⊆ e.source := by
      intro q hq
      obtain ⟨r,hr,heq⟩ := hPI hq
      exact (Subtype.val_injective heq) ▸ hr
    have him : e '' U₀ = Φ '' (P ×ˢ B) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨i z,hz,(heΦ z (hU₁ hz)).symm⟩
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨q,hq,heq⟩ := hPI hz
        refine ⟨q,?_,(heΦ q hq).trans (congrArg Φ heq)⟩
        change i q ∈ P ×ˢ B
        rw [heq]
        exact hz
    rw [← him]
    exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU₀ hU₁
  have hInj : InjOn Φ (univ ×ˢ B) := by
    rintro ⟨g,v⟩ hg ⟨h,w⟩ hh heq
    have heq' : α.action g (σ v) = α.action h (σ w) := heq
    have hNear : α.action (h⁻¹ * g) (σ v) = σ w := by
      rw [α.mul,heq',← α.mul,inv_mul_cancel,α.one]
    have hG : h⁻¹ * g ∈ P := hMap (h⁻¹ * g) v w hg.2 hh.2 hNear
    have hl : Φ (h⁻¹ * g,v) = Φ (1,w) := hNear.trans (α.one (σ w)).symm
    have hL := hLoc (hPI (show (h⁻¹ * g,v) ∈ P ×ˢ B from ⟨hG,hg.2⟩))
      (hPI (show ((1 : H),w) ∈ P ×ˢ B from ⟨hP₀,hh.2⟩)) hl
    have hgg : g = h :=
      (inv_mul_eq_one.mp (congrArg (Prod.fst : H × V → H) hL)).symm
    have hvw : v = w := congrArg (Prod.snd : H × V → V) hL
    exact Prod.ext hgg hvw
  let R := Φ '' (univ ×ˢ B)
  have hInv (g : H) : α.action g '' R = R := by
    ext y
    constructor
    · rintro ⟨x,⟨⟨h,v⟩,hv,rfl⟩,rfl⟩
      exact ⟨(g*h,v),⟨mem_univ _,hv.2⟩,α.mul g h (σ v)⟩
    · rintro ⟨⟨h,v⟩,hv,rfl⟩
      refine ⟨Φ (g⁻¹*h,v),⟨(g⁻¹*h,v),⟨mem_univ _,hv.2⟩,rfl⟩,?_⟩
      change α.action g (α.action (g⁻¹*h) (σ v)) = α.action h (σ v)
      rw [← α.mul,← mul_assoc,mul_inv_cancel,one_mul]
  have hCover : R = ⋃ g : H, α.action g '' (Φ '' (P ×ˢ B)) := by
    ext y
    constructor
    · rintro ⟨⟨g,v⟩,hv,rfl⟩
      exact mem_iUnion.mpr ⟨g,Φ (1,v),⟨(1,v),⟨hP₀,hv.2⟩,rfl⟩,
        congrArg (α.action g) (α.one (σ v))⟩
    · intro hy
      obtain ⟨g,x,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hy
      have hx : Φ z ∈ R := ⟨z,⟨mem_univ _,hz.2⟩,rfl⟩
      have hImg : α.action g (Φ z) ∈ α.action g '' R := ⟨Φ z,hx,rfl⟩
      rw [hInv g] at hImg
      exact hImg
  have hR : IsOpen R := by
    rw [hCover]
    exact isOpen_iUnion (fun g ↦ (nativeActionTranslate α g).isOpenMap _ hOpenBase)
  have hpR : p ∈ R := ⟨(1,0),⟨mem_univ _,hBz⟩,native_actionSlice_base α p ι⟩
  exact ⟨P,B,hP,hP₀,hB,hBz,fun _ hz ↦ hB₀U hz.1,hMap,hOpenBase,hInj,hR,hpR,hInv⟩

#print axioms nativeActionTranslate
#print axioms native_actionSlice_saturated_open_injective
end CannasHarness.Smooth.Ch24ActualSaturatedSlice

