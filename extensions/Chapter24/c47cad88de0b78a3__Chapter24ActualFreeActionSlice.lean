import CannasHarness.Chapter24ActualNativeSliceParameter

/-! At an actual free point, the literal action map on a true
transverse parameter admits an open smooth inverse. Only one local
native chart is constructed, with no orbit saturation or quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFreeActionSlice

open Ch24ActualNativeSliceParameter Ch24ActualSliceComplement
open Ch24ActualOpenLevel Ch30ActualSliceLevelAtlas Ch30ActualCoverLiouville

/-- The native product charts, stated over the Cartesian normed model. -/
abbrev nativeActionSliceProductCharts (C H F : Type)
    [TopologicalSpace C] [TopologicalSpace H] [ChartedSpace C H] [TopologicalSpace F] :
    ChartedSpace (C × F) (H × F) :=
  inferInstanceAs (ChartedSpace (ModelProd C F) (H × F))

variable {C F K H M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group H] [TopologicalSpace H] [ChartedSpace C H]
  [TopologicalSpace M] [ChartedSpace K M]
  (α : SmoothAction C H K M) (p : M) (T : F →L[ℝ] K)

local notation "IC" => 𝓘(ℝ,C)
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod IC IF

/-- Genuine native infinitesimal map of the orbit at p. -/
def nativeActionSliceGenerator : C →L[ℝ] K :=
  mfderiv IC IK (fun g : H ↦ α.action g p) 1

/-- The literal original action on the literal inverse-chart parameter. -/
def nativeActionSliceMap (z : H × F) : M :=
  α.action z.1 (nativeSliceParameter p T z.2)

omit [Group H] [ChartedSpace C H] in
def nativeActionSliceDomain : Opens (H × F) :=
  ⟨univ ×ˢ (nativeSliceDomain p T : Set F),isOpen_univ.prod (nativeSliceDomain p T).isOpen⟩

local notation "σ" => nativeSliceParameter p T
local notation "Φ" => nativeActionSliceMap α p T
local notation "U" => nativeActionSliceDomain (H := H) p T

theorem native_actionSlice_base : Φ ((1 : H),0) = p :=
  (congrArg (α.action 1) (native_slice_parameter_zero p T)).trans (α.one p)

variable [IsManifold 𝓘(ℝ,K) ∞ M]

theorem native_actionSlice_smoothOn : ContMDiffOn IP IK ∞ Φ (U : Set (H × F)) := by
  have hs : ContMDiffOn IP IK ∞ (σ ∘ (Prod.snd : H × F → F)) (U : Set (H × F)) :=
    (native_slice_parameter_smoothOn p T).comp contMDiff_snd.contMDiffOn (fun _ hz ↦ hz.2)
  exact α.smooth.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk hs)

/-- The actual derivative at (1,0), not a supplied rank condition.
Both axes are the true orbit derivative and the chosen inclusion. -/
theorem native_actionSlice_derivative :
    (mfderiv IP IK Φ ((1 : H),0) : (C × F) →L[ℝ] K) =
      (nativeActionSliceGenerator α p).comp (ContinuousLinearMap.fst ℝ C F) +
        T.comp (ContinuousLinearMap.snd ℝ C F) := by
  have h₀ : ((1 : H),(0 : F)) ∈ (U : Set (H × F)) := ⟨mem_univ _,native_slice_zero_mem p T⟩
  have hsAt := (native_actionSlice_smoothOn α p T ((1 : H),(0 : F)) h₀).contMDiffAt
    ((U).isOpen.mem_nhds h₀)
  have hD := mfderiv_prod_eq_add_comp (I := IC) (I' := IF) (I'' := IK)
    (hsAt.mdifferentiableAt (by simp))
  have h₁ : (fun g : H ↦ Φ (g,0)) = fun g ↦ α.action g p :=
    funext (fun g ↦ congrArg (α.action g) (native_slice_parameter_zero p T))
  have h₂ : (fun z : F ↦ Φ (1,z)) = σ :=
    funext (fun z ↦ α.one (σ z))
  let dl : (H → M) → (C →L[ℝ] K) := fun k ↦ mfderiv IC IK k (1 : H)
  let dr : (F → M) → (F →L[ℝ] K) := fun k ↦ mfderiv IF IK k (0 : F)
  have hL : dl (fun g : H ↦ Φ (g,0)) = nativeActionSliceGenerator α p :=
    congrArg dl h₁
  have hR : dr (fun z : F ↦ Φ (1,z)) = T :=
    (congrArg dr h₂).trans (native_slice_parameter_derivative p T)
  change (mfderiv IP IK Φ ((1 : H),0) : (C × F) →L[ℝ] K) =
    (mfderiv IC IK (fun g : H ↦ Φ (g,0)) (1 : H) : C →L[ℝ] K).comp
      (ContinuousLinearMap.fst ℝ C F) +
    (mfderiv IF IK (fun z : F ↦ Φ (1,z)) (0 : F) : F →L[ℝ] K).comp
      (ContinuousLinearMap.snd ℝ C F) at hD
  exact hD.trans (congrArg₂ (fun (B : C →L[ℝ] K) (J : F →L[ℝ] K) ↦
    B.comp (ContinuousLinearMap.fst ℝ C F) + J.comp (ContinuousLinearMap.snd ℝ C F)) hL hR)

section Inverse

variable [FiniteDimensional ℝ C] [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ,C) ∞ H]

local notation "S" => nativeActionSliceGenerator α p
local notation "V" => actualSliceComplement S
local notation "ι" => Submodule.subtypeL (actualSliceComplement S)
local notation "UV" => nativeActionSliceDomain (H := H) p ι
local notation "IV" => 𝓘(ℝ,C × V)

def nativeActionSliceCenter : UV :=
  ⟨((1 : H),(0 : V)),mem_univ _,native_slice_zero_mem p ι⟩

/-- Native inverse function theorem on the actual open product
domain. Input is the actual orbit differential injectivity. The
target contains the original point p and inverse has smooth native
coordinates there; this is not an N-saturated trivialization. -/
theorem native_free_actionSlice_localInverse (hS : Injective S) :
    letI := nativeActionSliceProductCharts C H V
    ∃ a : PartialDiffeomorph IV IK UV M ∞,
      nativeActionSliceCenter α p ∈ a.source ∧ p ∈ a.target ∧
      (∀ z ∈ a.source,a z = nativeActionSliceMap α p ι z.val) ∧
      ∀ x ∈ a.target, nativeActionSliceMap α p ι (a.symm x).val = x := by
  letI := nativeActionSliceProductCharts C H V
  letI : IsManifold IV ∞ (H × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := IC) (I' := 𝓘(ℝ,V)) H V
  let φ := nativeActionSliceMap α p ι
  let x := nativeActionSliceCenter α p
  let f : UV → M := fun z ↦ φ z.val
  have hφ : ContMDiffOn IV IK ∞ φ (UV : Set (H × V)) := by
    simpa only [modelWithCornersSelf_prod] using native_actionSlice_smoothOn α p ι
  have hf : ContMDiff IV IK ∞ f := by
    intro z
    exact contMDiffAt_subtype_iff.mpr ((hφ z.val z.property).contMDiffAt ((UV).isOpen.mem_nhds z.property))
  have hφAt := (hφ x.val x.property).contMDiffAt ((UV).isOpen.mem_nhds x.property)
  let B := actualSliceSum S
  have hD : (mfderiv IV IK φ x.val : (C × V) →L[ℝ] K) = B := by
    let Q (I : ModelWithCorners ℝ (C × V) (C × V)) : (C × V) →L[ℝ] K :=
      mfderiv I IK φ x.val
    have hI : Q IV = Q (ModelWithCorners.prod IC 𝓘(ℝ,V)) := congrArg Q modelWithCornersSelf_prod
    exact hI.trans (native_actionSlice_derivative α p ι)
  let i : UV → H × V := Subtype.val
  have hi : ContMDiff IV IV ∞ i := contMDiff_subtype_val
  have hIb := actual_openInclusion_derivative_bijective (E := C × V) UV x
  have hd : (mfderiv IV IK f x : (C × V) →L[ℝ] K) =
      B.comp (mfderiv IV IV i x) := by
    calc
      _ = (mfderiv IV IK φ x.val : (C × V) →L[ℝ] K).comp (mfderiv IV IV i x) :=
        mfderiv_comp x (hφAt.mdifferentiableAt (by simp))
          (hi.mdifferentiableAt (by simp))
      _ = _ := congrArg (fun J : (C × V) →L[ℝ] K ↦ J.comp (mfderiv IV IV i x)) hD
  have hR : Surjective (mfderiv IV IK f x : (C × V) →L[ℝ] K) := by
    rw [hd]
    exact (actual_sliceSum_bijective S hS).2.comp hIb.2
  let Z := Fin 0 → ℝ
  have hZ : Module.finrank ℝ Z = 0 := Module.finrank_zero_of_subsingleton
  have hDim : Module.finrank ℝ (C × V) = Module.finrank ℝ K + Module.finrank ℝ Z :=
    (actualSliceSumEquiv S hS).toLinearEquiv.finrank_eq.trans (by rw [hZ,Nat.add_zero])
  let c := actualCoverTargetChart (E := C × V) x
  let d := actualCoverTargetChart (E := K) (f x)
  let q : C × V → UV := c.symm
  let dc : M → K := d
  let g := dc ∘ (f ∘ q)
  let W := c.target ∩ (f ∘ q) ⁻¹' d.source
  have hxc : x ∈ c.source := mem_chart_source (C × V) x
  have hcx : c x ∈ c.target := c.map_source hxc
  have hxd : f x ∈ d.source := mem_chart_source K (f x)
  have hqx : q (c x) = x := c.left_inv hxc
  have hfx : f (q (c x)) = f x := congrArg f hqx
  have hxW : c x ∈ W := by
    refine ⟨hcx,?_⟩
    change f (q (c x)) ∈ d.source
    rw [hfx]
    exact hxd
  have hq : ContMDiffOn IV IV ∞ q c.target := c.symm.contMDiffOn
  have hFQ : ContMDiffOn IV IK ∞ (f ∘ q) c.target := hf.comp_contMDiffOn hq
  have hW : IsOpen W := hFQ.continuousOn.isOpen_inter_preimage c.open_target d.open_source
  have hg : ContDiffOn ℝ ∞ g W :=
    (d.contMDiffOn.comp (hFQ.mono inter_subset_left) (fun _ hy ↦ hy.2)).contDiffOn
  let A₀ := ((mdifferentiable_chart (I := IV) x).symm).mfderiv hcx
  let D₀ := (mdifferentiable_chart (I := IK) (f x)).mfderiv hxd
  let Dx : UV → (C × V) →L[ℝ] K := fun z ↦ mfderiv IV IK f z
  let Dy : M → K →L[ℝ] K := fun y ↦ mfderiv IK IK dc y
  have hqAt := (hq (c x) hcx).contMDiffAt (c.open_target.mem_nhds hcx)
  have hdAt : ContMDiffAt IK IK ∞ dc (f (q (c x))) :=
    (d.contMDiffOn _ hxW.2).contMDiffAt (d.open_source.mem_nhds hxW.2)
  have hfqAt : ContMDiffAt IV IK ∞ (f ∘ q) (c x) := hf.contMDiffAt.comp _ hqAt
  have hd₁ : (mfderiv IV IK (f ∘ q) (c x) : (C × V) →L[ℝ] K) =
      (Dx (q (c x))).comp A₀.toContinuousLinearMap :=
    mfderiv_comp (c x) (hf.mdifferentiableAt (by simp)) (hqAt.mdifferentiableAt (by simp))
  have hd₂ : (mfderiv IV IK g (c x) : (C × V) →L[ℝ] K) =
      (Dy (f (q (c x)))).comp (mfderiv IV IK (f ∘ q) (c x)) :=
    mfderiv_comp (c x) (hdAt.mdifferentiableAt (by simp)) (hfqAt.mdifferentiableAt (by simp))
  have hdg : fderiv ℝ g (c x) = (Dy (f x)).comp ((Dx x).comp A₀.toContinuousLinearMap) := by
    rw [← mfderiv_eq_fderiv]
    exact hd₂.trans (congrArg₂ (fun (A : K →L[ℝ] K) (J : (C × V) →L[ℝ] K) ↦ A.comp J)
      (congrArg Dy hfx) (hd₁.trans (congrArg (fun J : (C × V) →L[ℝ] K ↦
        J.comp A₀.toContinuousLinearMap) (congrArg Dx hqx))))
  have hRg : Surjective (fderiv ℝ g (c x)) := by
    rw [hdg]
    exact D₀.surjective.comp (hR.comp A₀.surjective)
  obtain ⟨r,hr,hrW,hrf⟩ :=
    exists_actual_CInfinity_split_projection_chart (K := Z) g W hW hg (c x) hxW hRg hDim
  let e : (K × Z) ≃L[ℝ] K := ContinuousLinearEquiv.prodUnique ℝ K Z
  let t := r.trans e.toDiffeomorph.toPartialDiffeomorph
  let a := c.trans (t.trans d.symm)
  have htx : c x ∈ t.source := ⟨hr,mem_univ _⟩
  have htEq (y : C × V) (hy : y ∈ t.source) : t y = g y := hrf y hy.1
  have htT : t (c x) ∈ d.target := by
    rw [htEq _ htx]
    exact d.map_source hxW.2
  have hxa : x ∈ a.source := ⟨hxc,htx,htT⟩
  have hEq (z : UV) (hz : z ∈ a.source) : a z = φ z.val := by
    change d.symm (t (c z)) = f z
    have htz : c z ∈ t.source := hz.2.1
    have hzW : c z ∈ W := hrW htz.1
    rw [htEq _ htz]
    exact (d.left_inv hzW.2).trans (congrArg f (c.left_inv hz.1))
  have hp : a x = p := (hEq x hxa).trans (native_actionSlice_base α p ι)
  have hpt : p ∈ a.target := by
    have hh := a.map_source hxa
    simpa only [hp] using hh
  refine ⟨a,hxa,hpt,hEq,?_⟩
  intro y hy
  exact (hEq (a.symm y) (a.map_target hy)).symm.trans (a.right_inv hy)

end Inverse

#print axioms native_actionSlice_base
#print axioms native_actionSlice_smoothOn
#print axioms native_actionSlice_derivative
#print axioms native_free_actionSlice_localInverse
end CannasHarness.Smooth.Ch24ActualFreeActionSlice

