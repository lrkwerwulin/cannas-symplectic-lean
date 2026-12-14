import CannasHarness.Chapter11HoferNativeBishopPositiveHorizontalPatchSeamGap

/-! Actual scalar height derivatives of the given normalized Bishop
subsequence at the fixed real seam. The ordinary reflected fderiv is
not assumed nonzero or differentiable by default. At a nonzero limit
jet, convergence supplies eventual differentiability of the given
coordinate representatives, and uniqueness on the real left cap
identifies their composed scalar derivatives with the original ones. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

private theorem native_hofer_closed_left_unique_diff :
    UniqueDiffOn ℝ nativeHoferCRClosedLeft := by
  have hC : Convex ℝ nativeHoferCRClosedLeft := by
    intro x hx y hy a b ha hb _
    change a*x.1+b*y.1≤0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  have hsub : nativeHoferCROpenLeft⊆nativeHoferCRClosedLeft :=
    fun x hx=>show x.1≤0 from (show x.1<0 from hx).le
  have hin : nativeHoferCROpenLeft⊆interior nativeHoferCRClosedLeft :=
    interior_maximal hsub native_hofer_CR_open_left_isOpen
  exact uniqueDiffOn_convex hC ⟨(-1,0),hin (by norm_num [nativeHoferCROpenLeft])⟩

omit [T2Space M] [IsManifold IE ∞ M] in
theorem native_hofer_actual_nonzero_original_pair_jet_implies_nonzero_chart_jet
    (Q : OpenPartialHomeomorph W (ℝ×M))
    (hQ : ContMDiffOn IW IC ∞ Q Q.source)
    (g : P→W) (z : P) (hz : g z∈Q.source) (hg : DifferentiableAt ℝ g z)
    (hNative : ¬(fderiv ℝ (fun w=>(Q (g w)).1) z=0 ∧
      mfderiv IP IE (fun w=>(Q (g w)).2) z=0)) : fderiv ℝ g z≠0 := by
  intro hzero
  have hQd : ContMDiffAt IW IC ∞ Q (g z) := (hQ _ hz).contMDiffAt (Q.open_source.mem_nhds hz)
  have hAc : ContDiffAt ℝ ∞ (Prod.fst∘(Q : W→ℝ×M)) (g z) :=
    (contMDiffAt_fst.comp (g z) hQd).contDiffAt
  have hA := hAc.differentiableAt (by simp)
  have hU := (contMDiffAt_snd.comp (g z) hQd).mdifferentiableAt (by simp)
  have hG : HasFDerivAt g 0 z := hzero ▸ hg.hasFDerivAt
  have ha := (hA.hasFDerivAt.comp z hG).fderiv
  have hu := (hU.hasMFDerivAt.comp z hG.hasMFDerivAt).mfderiv
  rw [ContinuousLinearMap.comp_zero] at ha hu
  exact hNative ⟨ha,hu⟩

omit [T2Space M] in
theorem actual_native_bishop_Cayley_original_seam_scaled_height_nonnegative
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ)
    (n : ℕ) (z : P) (hz : z.1=0) :
    0≤fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) z domainS := by
  let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  have hB : T z∈nativeRoundBoundary r :=
    (actual_native_Cayley_seam_first_axis_is_positive_outward_unit hr (hρ n)
      (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n)) z hz).1
  have hOut := (actual_native_bishop_original_disk_outward_poisson_fatou_lower F hr hα hX hJ n (T z) hB).2.2
  rw [actual_native_bishop_Cayley_seam_original_outward_height_scale F hr b ρ hρ height n z hz]
  exact mul_nonneg (native_hofer_Cayley_seam_normal_factor_pos_le r (ρ n) z.2 (hρ n)).1.le hOut

theorem actual_native_bishop_same_Cayley_seam_height_and_nonzero_jet_slope_limit
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M)) (hQ : ContMDiffOn IW IC ∞ Q Q.source)
    (p : P) (γ : ℝ) (C : Set W) (N : NNReal) (hC : IsCompact C) (hCQ : C⊆Q.source)
    (σ : ℕ→ℕ) (g : P→W) (D : P→L)
    (hLim : let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
      NativeHoferCRFixedWindowC1Limit p γ C N (fun n=>nativeHoferEvenOddExtension (v n)) σ g D)
    (hCore : ∀ n z,z∈ball p γ∩nativeHoferCROpenLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
        nativeHoferBishopCayleyProjection F b ρ (σ n) z)
      y∈Q.target ∧ Q.symm y∈C) :
    let a := fun z=>(Q (g z)).1
    ∀ z∈ball p γ,z.1=0→a z=height ∧
      (fderiv ℝ g z≠0→
        Tendsto (fun n=>fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) z domainS)
          atTop (𝓝 (fderiv ℝ a z domainS))) := by
  let V := ball p γ
  let Lft := nativeHoferCRClosedLeft∩V
  let a₀ := fun w : W=>(Q w).1
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun n=>nativeHoferEvenOddExtension (v (σ n))
  let y := fun n z=>(nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) z,
    nativeHoferBishopCayleyProjection F b ρ (σ n) z)
  let a := a₀∘g
  have hA₀ : ContDiffOn ℝ ∞ a₀ Q.source := (contMDiff_fst.comp_contMDiffOn hQ).contDiffOn
  have hAC : ContinuousOn (fderiv ℝ a₀) Q.source :=
    hA₀.continuousOn_fderiv_of_isOpen Q.open_source (by simp)
  have hT (n : ℕ) (z : P) (hz : z∈Lft) : y n z∈Q.target ∧ Q.symm (y n z)∈C :=
    actual_native_bishop_Cayley_compact_chart_core_covers_seam
      F hr b ρ height hρ (σ n) Q isOpen_ball hC hCQ (hCore n) z ⟨hz.2,hz.1⟩
  have hF (n : ℕ) (z : P) (hz : z∈Lft) : f n z=Q.symm (y n z) :=
    native_hofer_even_odd_left _ hz.1
  have hEq (n : ℕ) (z : P) (hz : z∈Lft) : Q (f n z)=y n z :=
    (congrArg Q (hF n z hz)).trans (Q.right_inv (hT n z hz).1)
  have hIm (n : ℕ) (z : P) (hz : z∈Lft) : f n z∈Q.source := by
    rw [hF n z hz]
    exact hCQ (hT n z hz).2
  dsimp only
  intro z hz hzero
  have hzV : z∈Lft := ⟨hzero.le,hz⟩
  have hgQ : g z∈Q.source := hCQ (hLim.values_in_range (ball_subset_closedBall hz))
  have hv : Tendsto (fun n=>f n z) atTop (𝓝 (g z)) :=
    hLim.values_uniform.tendsto_at (ball_subset_closedBall hz)
  have hjet : Tendsto (fun n=>fderiv ℝ (f n) z) atTop (𝓝 (fderiv ℝ g z)) := by
    rw [(hLim.has_derivative z hz).fderiv]
    exact hLim.derivatives_uniform.tendsto_at (ball_subset_closedBall hz)
  have hLift : Tendsto (fun n=>a₀ (f n z)) atTop (𝓝 (a z)) :=
    ((hA₀.continuousOn _ hgQ).continuousAt (Q.open_source.mem_nhds hgQ)).tendsto.comp hv
  have hEach (n : ℕ) : a₀ (f n z)=height := by
    have hTrace := actual_native_cayley_boundary_trace hr (hρ (σ n))
      (nativeCayleyRadialDir (b (σ n))) (native_cayley_radial_dir_unit (b (σ n)))
      (F.projection (σ n)) ι (F.filling (σ n)) (F.height (σ n)) (F.boundaryHeight (σ n))
      (F.boundaryHeight (σ n)-height) K (F.filling_image (σ n)) (F.disk_constant_height (σ n))
      (F.boundary_filling (σ n)) z hzero
    exact (congrArg Prod.fst (hEq n z hzV)).trans (hTrace.2.1.trans (by ring))
  have hLift₀ : Tendsto (fun _ : ℕ=>height) atTop (𝓝 (a z)) := hLift.congr hEach
  refine ⟨tendsto_nhds_unique hLift₀ tendsto_const_nhds,?_⟩
  intro hNZ
  have hFdiff : ∀ᶠ n in atTop,DifferentiableAt ℝ (f n) z := by
    have hNe := hjet.eventually (isOpen_compl_singleton.mem_nhds
      (show fderiv ℝ g z∈({0}:Set L)ᶜ from hNZ))
    exact hNe.mono (fun n hn=>by
      by_contra hnot
      exact hn (fderiv_zero_of_not_differentiableAt hnot))
  have hA₀Diff (w : W) (hw : w∈Q.source) : DifferentiableAt ℝ a₀ w :=
    ((hA₀ w hw).contDiffAt (Q.open_source.mem_nhds hw)).differentiableAt (by simp)
  have hn₁ : Tendsto (fun n=>fderiv ℝ a₀ (f n z)) atTop (𝓝 (fderiv ℝ a₀ (g z))) :=
    ((hAC _ hgQ).continuousAt (Q.open_source.mem_nhds hgQ)).tendsto.comp hv
  have hn₂ : Tendsto (fun n=>fderiv ℝ (f n) z domainS) atTop (𝓝 (fderiv ℝ g z domainS)) :=
    ((ContinuousLinearMap.apply ℝ W domainS).continuous.tendsto _).comp hjet
  have hEval : Continuous (fun x : (W→L[ℝ]ℝ)×W=>x.1 x.2) :=
    (isBoundedBilinearMap_apply (𝕜:=ℝ) (F:=ℝ)).continuous
  have hn : Tendsto (fun n=>fderiv ℝ a₀ (f n z) (fderiv ℝ (f n) z domainS)) atTop
      (𝓝 (fderiv ℝ a₀ (g z) (fderiv ℝ g z domainS))) :=
    (hEval.tendsto _).comp (hn₁.prodMk_nhds hn₂)
  have hDerA := ((hA₀Diff _ hgQ).hasFDerivAt.comp z (hLim.has_derivative z hz)).fderiv
  rw [←(hLim.has_derivative z hz).fderiv] at hDerA
  have hAt : fderiv ℝ a z domainS=fderiv ℝ a₀ (g z) (fderiv ℝ g z domainS) :=
    congrArg (fun A : P→L[ℝ]ℝ=>A domainS) hDerA
  rw [←hAt] at hn
  apply hn.congr'
  filter_upwards [hFdiff] with n hdf
  let T := nativeCayleyDiskChart r (ρ (σ n)) (nativeCayleyRadialDir (b (σ n)))
  have hTz : T z∈F.neighborhood (σ n) := F.roundClosed_subset (σ n)
    (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ (σ n)) (hρ (σ n)) (b (σ n)) hzero.le)
  have hOrigDiff : DifferentiableAt ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) z := by
    have hh := ((F.height_smooth (σ n) _ hTz).contDiffAt
      ((F.isOpen_neighborhood (σ n)).mem_nhds hTz)).differentiableAt (by simp)
    exact (hh.hasFDerivAt.comp z (native_cayley_left_hasFDerivAt hr (hρ (σ n)) _ z hzero.le)
      |>.sub_const _).differentiableAt
  have hCom := ((hA₀Diff _ (hIm n z hzV)).hasFDerivAt.comp z hdf.hasFDerivAt)
  have hFde : fderiv ℝ (a₀∘f n) z=fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) z := by
    have hU := (native_hofer_closed_left_unique_diff.inter isOpen_ball) z hzV
    rw [←fderivWithin_eq_fderiv hU hCom.differentiableAt,←fderivWithin_eq_fderiv hU hOrigDiff]
    exact fderivWithin_congr' (fun w hw=>congrArg Prod.fst (hEq n w hw)) hzV
  exact congrArg (fun A : P→L[ℝ]ℝ=>A domainS) (hCom.fderiv.symm.trans hFde)

#print axioms native_hofer_actual_nonzero_original_pair_jet_implies_nonzero_chart_jet
#print axioms actual_native_bishop_Cayley_original_seam_scaled_height_nonnegative
#print axioms actual_native_bishop_same_Cayley_seam_height_and_nonzero_jet_slope_limit
end CannasHarness.Smooth.Ch11HoferNativeBoundary
