import CannasHarness.Chapter24ActualSaturatedInverseWindow

/-! Glue the actual saturated inverse by explicit left translations
of the very same local inverse. No orbit quotient is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSaturatedSmoothInverse

open Ch24ActualSliceComplement Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice
open Ch24ActualSaturatedInverseWindow

variable {C K H M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group H] [TopologicalSpace H] [ChartedSpace C H] [LieGroup 𝓘(ℝ,C) ∞ H]
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold 𝓘(ℝ,K) ∞ M]
  (α : SmoothAction C H K M) (p : M)

local notation "S" => nativeActionSliceGenerator α p
local notation "V" => actualSliceComplement S
local notation "ι" => Submodule.subtypeL (actualSliceComplement S)
local notation "Φ" => nativeActionSliceMap α p ι
local notation "σ" => nativeSliceParameter p ι
local notation "U" => nativeActionSliceDomain (H := H) p ι
local notation "IC" => 𝓘(ℝ,C)
local notation "IF" => 𝓘(ℝ,V)
local notation "IP" => ModelWithCorners.prod IC IF
local notation "IV" => 𝓘(ℝ,C × V)
local notation "IK" => 𝓘(ℝ,K)

omit [FiniteDimensional ℝ C] in
/-- The entire literal open product maps diffeomorphically to its
actual open image. At a point represented by (n,v), the inverse is
locally z ↦ n·e⁻¹(n⁻¹·z), with left multiplication in the first factor.
No smoothness of a globally chosen inverse is assumed. -/
theorem native_actionSaturated_diffeomorph_from_window :
    letI := nativeActionSliceProductCharts C H V
    ∀ (e : PartialDiffeomorph IV IK U M ∞) (B : Opens V) (R : Opens M),
      B ≤ nativeSliceDomain p ι →
      (∀ z ∈ e.source, e z = Φ z.val) →
      (∀ v ∈ (B : Set V), ∃ z : U, z ∈ e.source ∧ z.val = ((1 : H),v)) →
      (R : Set M) = Φ '' (nativeSaturatedProductDomain (H := H) B : Set (H × V)) →
      InjOn Φ (nativeSaturatedProductDomain (H := H) B : Set (H × V)) →
      ∃ d : Diffeomorph IV IK (nativeSaturatedProductDomain (H := H) B) R ∞,
        ∀ z, (d z).val = Φ z.val := by
  letI := nativeActionSliceProductCharts C H V
  letI : IsManifold IV ∞ (H × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := IC) (I' := IF) H V
  intro e B R hDom hE hBase hR hInj
  let T := nativeSaturatedProductDomain (H := H) B
  have hTU : (T : Set (H × V)) ⊆ (U : Set (H × V)) :=
    fun _ hz ↦ ⟨hz.1,hDom hz.2⟩
  let f : T → R := fun z ↦ ⟨Φ z.val,by
    change Φ z.val ∈ (R : Set M)
    rw [hR]
    exact ⟨z.val,z.property,rfl⟩⟩
  have hf : Bijective f := by
    constructor
    · intro u v huv
      exact Subtype.ext (hInj u.property v.property (congrArg (Subtype.val : R → M) huv))
    · intro y
      have hy : y.val ∈ (R : Set M) := y.property
      rw [hR] at hy
      obtain ⟨z,hz,heq⟩ := hy
      exact ⟨⟨z,hz⟩,Subtype.ext heq⟩
  let F := Equiv.ofBijective f hf
  let iR : R → M := Subtype.val
  let iU : U → H × V := Subtype.val
  let iT : T → H × V := Subtype.val
  have hiU : ContMDiff IV IV ∞ iU := contMDiff_subtype_val
  have hiR : ContMDiff IK IK ∞ iR := contMDiff_subtype_val
  have hΦ : ContMDiffOn IV IK ∞ Φ (U : Set (H × V)) := by
    simpa only [modelWithCornersSelf_prod] using native_actionSlice_smoothOn α p ι
  have hfM : ContMDiff IV IK ∞ (iR ∘ f) := by
    intro z
    exact contMDiffAt_subtype_iff.mpr
      ((hΦ z.val (hTU z.property)).contMDiffAt ((U).isOpen.mem_nhds (hTU z.property)))
  have hfS : ContMDiff IV IK ∞ f := (ContMDiff.subtypeVal_comp_iff R f).mp hfM
  have hTranslate (g : H) : ContMDiff IK IK ∞ (α.action g) :=
    α.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hLeft (g : H) : ContMDiff IV IV ∞ (fun z : H × V ↦ (g*z.1,z.2)) := by
    have hFst : ContMDiff IP IC ∞ (fun z : H × V ↦ g*z.1) :=
      contMDiff_const.mul contMDiff_fst
    have hSnd : ContMDiff IP IF ∞ (Prod.snd : H × V → V) := contMDiff_snd
    simpa only [modelWithCornersSelf_prod] using hFst.prodMk hSnd
  have heInv : ContMDiffOn IK IV ∞ (iU ∘ e.symm) e.target := hiU.comp_contMDiffOn e.symm.contMDiffOn
  let W := e.target ∩ (iU ∘ e.symm) ⁻¹' (T : Set (H × V))
  have hW : IsOpen W := heInv.continuousOn.isOpen_inter_preimage e.open_target T.isOpen
  have hG : ContMDiff IK IV ∞ F.symm := by
    intro y
    let x := F.symm y
    let n := x.val.1
    let v := x.val.2
    let back := α.action n⁻¹
    let shift : H × V → H × V := fun z ↦ (n*z.1,z.2)
    let g : M → H × V := shift ∘ (iU ∘ e.symm) ∘ back
    have hxy : f x = y := F.apply_symm_apply y
    have hΦxy : Φ x.val = y.val := congrArg iR hxy
    obtain ⟨q,hq,hqv⟩ := hBase v x.property.2
    have hev : e q = σ v :=
      (hE q hq).trans ((congrArg Φ hqv).trans (α.one (σ v)))
    have hBack : back y.val = σ v := by
      rw [← hΦxy]
      change α.action n⁻¹ (α.action n (σ v)) = σ v
      rw [← α.mul,inv_mul_cancel,α.one]
    have hEback : e.symm (back y.val) = q :=
      (congrArg (e.symm : M → U) (hBack.trans hev.symm)).trans (e.left_inv hq)
    have hyW : back y.val ∈ W := by
      constructor
      · rw [hBack,← hev]
        exact e.map_source hq
      · change iU (e.symm (back y.val)) ∈ (T : Set (H × V))
        rw [hEback]
        have hq₂ := congrArg (Prod.snd : H × V → V) hqv
        refine ⟨mem_univ _,?_⟩
        change q.val.2 ∈ (B : Set V)
        rw [hq₂]
        exact x.property.2
    let b := back ∘ iR
    have hb : ContMDiff IK IK ∞ b := (hTranslate n⁻¹).comp hiR
    have hbN : ∀ᶠ z in 𝓝 y, b z ∈ W := (hb y).continuousAt.preimage_mem_nhds (hW.mem_nhds hyW)
    have heOn : ContMDiffOn IK IV ∞ (iU ∘ e.symm) W := heInv.mono inter_subset_left
    have heAt := (heOn (b y) hyW).contMDiffAt (hW.mem_nhds hyW)
    have hgAt : ContMDiffAt IK IV ∞ (g ∘ iR) y :=
      (hLeft n).contMDiffAt.comp y (heAt.comp y hb.contMDiffAt)
    have hAgree : (iT ∘ F.symm) =ᶠ[𝓝 y] (g ∘ iR) := by
      filter_upwards [hbN] with z hz
      let q₀ := e.symm (b z)
      have hq₀ : q₀ ∈ e.source := e.map_target hz.1
      have hqT : q₀.val ∈ (T : Set (H × V)) := hz.2
      let u : T := ⟨shift q₀.val,mem_univ _,hqT.2⟩
      have hfu : f u = z := by
        apply Subtype.ext
        change α.action (n*q₀.val.1) (σ q₀.val.2) = z.val
        calc
          _ = α.action n (Φ q₀.val) := α.mul n q₀.val.1 (σ q₀.val.2)
          _ = α.action n (e q₀) := congrArg (α.action n) (hE q₀ hq₀).symm
          _ = α.action n (b z) := congrArg (α.action n) (e.right_inv hz.1)
          _ = z.val := by
            change α.action n (α.action n⁻¹ z.val) = z.val
            rw [← α.mul,mul_inv_cancel,α.one]
      have hzu : F.symm z = u := hf.1 ((show f (F.symm z) = z from F.apply_symm_apply z).trans hfu.symm)
      exact congrArg iT hzu
    exact (ContMDiffAt.subtypeVal_comp_iff T F.symm y).mp (hgAt.congr_of_eventuallyEq hAgree)
  exact ⟨{ toEquiv := F,contMDiff_toFun := hfS,contMDiff_invFun := hG },fun _ ↦ rfl⟩

#print axioms native_actionSaturated_diffeomorph_from_window
end CannasHarness.Smooth.Ch24ActualSaturatedSmoothInverse

