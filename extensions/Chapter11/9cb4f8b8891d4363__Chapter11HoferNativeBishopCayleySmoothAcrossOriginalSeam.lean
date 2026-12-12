import CannasHarness.Chapter11HoferNativeBishopCayleyRegularSeedJetCriterion

/-! The actual Cayley reparametrization has a nonpole open
neighborhood of the true seam point. The three original maps are
smooth on its genuine preimage of the supplied disk neighborhood.
No target boundary chart Q or reflected original disk is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_smooth_across_true_seam_without_target_chart
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) (z : P) (hz : z.1=0) :
    ∃ U : Set P,IsOpen U ∧ z∈U ∧
      ContMDiffOn IP IE ∞ (nativeHoferBishopCayleyProjection F b ρ n) U ∧
      ContDiffOn ℝ ∞ (nativeHoferBishopCayleyFixedHeight F b ρ height n) U ∧
      ContDiffOn ℝ ∞ (fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x n) U := by
  let c := nativeCayleyScale r (ρ n)
  let q := nativeCayleyRadialDir (b n)
  let T := nativeCayleyDiskChart r (ρ n) q
  let V := {x : P|nativeCayleyDenom c (Complex.equivRealProdCLM.symm x)≠0}
  let U := V∩T ⁻¹' F.neighborhood n
  have hDen : Continuous (fun x : P=>nativeCayleyDenom c (Complex.equivRealProdCLM.symm x)) :=
    continuous_const.sub (continuous_const.mul Complex.equivRealProdCLM.symm.continuous)
  have hV : IsOpen V := isOpen_ne_fun hDen continuous_const
  have hT : ContDiffOn ℝ ∞ T V := native_cayley_cartesian_chart_smooth r (ρ n) q
  have hU : IsOpen U := hT.continuousOn.isOpen_inter_preimage hV (F.isOpen_neighborhood n)
  have hzV : z∈V := native_cayley_denominator_ne_zero (native_cayley_scale_pos hr (hρ n)).le hz.le
  have hzN : T z∈F.neighborhood n := F.roundClosed_subset n
    (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n) hz.le)
  have hMap : MapsTo T U (F.neighborhood n) := fun _ h=>h.2
  have hTU := hT.mono (show U⊆V from inter_subset_left)
  exact ⟨U,hU,⟨hzV,hzN⟩,(F.projection_smooth n).comp hTU.contMDiffOn hMap,
    ((F.height_smooth n).comp hTU hMap).sub contDiffOn_const,(F.filling_smooth n).comp hTU hMap⟩

theorem native_hofer_signed_real_s_limit_from_actual_open_left
    (α : Form E M 1) (hα : α.IsSmooth)
    (u : P→M) (a : P→ℝ) {U : Set P} (hU : IsOpen U)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (z : P) (hz : z∈U) (hzero : z.1=0)
    (hLeft : ∀ x∈U,x.1<0→
      fderiv ℝ a x domainS=Form.eval₁ α (u x) (mfderiv IP IE u x domainT)) :
    fderiv ℝ a z domainS=Form.eval₁ α (u z) (mfderiv IP IE u z domainT) := by
  let f x := fderiv ℝ a x domainS
  let g := nativeCharacteristicColumn α u domainT
  have hF : ContinuousOn f U :=
    (ha.continuousOn_fderiv_of_isOpen hU (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)≤⊤))).clm_apply
      continuousOn_const
  have hG : ContinuousOn g U := native_characteristic_column_continuousOn α hα u hU hu domainT
  let l := 𝓝[nativeHoferCROpenLeft] z
  have hCL : z∈closure nativeHoferCROpenLeft := native_hofer_CR_closure_open_left.symm ▸ hzero.le
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCL
  have hF' : Tendsto f l (𝓝 (f z)) :=
    ((hF z hz).continuousAt (hU.mem_nhds hz)).continuousWithinAt
  have hG' : Tendsto g l (𝓝 (g z)) :=
    ((hG z hz).continuousAt (hU.mem_nhds hz)).continuousWithinAt
  have hEq : f =ᶠ[l] g := by
    have hUL : U∈l := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)
    have hLL : nativeHoferCROpenLeft∈l := self_mem_nhdsWithin
    filter_upwards [hUL,hLL] with x hx hxl
    exact hLeft x hx hxl
  exact tendsto_nhds_unique_of_eventuallyEq hF' hG' hEq

#print axioms actual_native_bishop_Cayley_smooth_across_true_seam_without_target_chart
#print axioms native_hofer_signed_real_s_limit_from_actual_open_left
end CannasHarness.Smooth.Ch11HoferNativeBoundary
