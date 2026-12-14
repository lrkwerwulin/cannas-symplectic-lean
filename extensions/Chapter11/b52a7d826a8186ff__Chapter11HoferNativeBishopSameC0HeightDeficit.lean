import CannasHarness.Chapter11HoferNativeBishopHeightDeficit

/-! Uniform C0 transfer of the genuine height deficits on a given
strict-left part of the common target chart. A positive center on
that same window supplies a fixed round inner circle inside the
window. No regularity of the limiting scalar beyond continuity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22500000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_Cayley_chart_C0_deficit_converges
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M)) (C : Set W) (hC : IsCompact C) (hCQ : C⊆Q.source)
    (σ : ℕ→ℕ) (g : P→W) {U : Set P} (hUL : U⊆nativeHoferCROpenLeft)
    (hg : MapsTo g U C)
    (hLim : TendstoUniformlyOn
      (fun n=>nativeHoferEvenOddExtension (nativeHoferBishopActualCayleyInChart F height Q.symm b ρ (σ n)))
      g atTop U)
    (hCore : ∀ n x,x∈U→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) x,
        nativeHoferBishopCayleyProjection F b ρ (σ n) x)
      y∈Q.target ∧ Q.symm y∈C) :
    TendstoUniformlyOn (fun n=>nativeHoferBishopCayleyHeightDeficit F b ρ height (σ n))
      (fun x=>height-(Q (g x)).1) atTop U := by
  let d := fun y : W=>height-(Q y).1
  let f := fun n=>nativeHoferEvenOddExtension (nativeHoferBishopActualCayleyInChart F height Q.symm b ρ (σ n))
  let w := fun n=>nativeHoferBishopCayleyHeightDeficit F b ρ height (σ n)
  let y := fun n x=>(nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) x,
    nativeHoferBishopCayleyProjection F b ρ (σ n) x)
  have hD : UniformContinuousOn d C :=
    hC.uniformContinuousOn_of_continuous (continuousOn_const.sub ((Q.continuousOn.mono hCQ).fst))
  have hF (n : ℕ) (x : P) (hx : x∈U) : f n x=Q.symm (y n x) :=
    native_hofer_even_odd_left _ (show x.1≤0 from (show x.1<0 from hUL hx).le)
  have hFC (n : ℕ) (x : P) (hx : x∈U) : f n x∈C := by
    rw [hF n x hx]
    exact (hCore n x hx).2
  have hEq (n : ℕ) (x : P) (hx : x∈U) : d (f n x)=w n x := by
    change height-(Q (f n x)).1=height-(y n x).1
    rw [hF n x hx,Q.right_inv (hCore n x hx).1]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hD'⟩ := Metric.uniformContinuousOn_iff.mp hD ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim δ hδ] with n hn x hx
  have hd := hD' (f n x) (hFC n x hx) (g x) (hg hx) (by simpa [dist_comm] using hn x hx)
  change dist (d (g x)) (w n x)<ε
  rw [←hEq n x hx,dist_comm]
  exact hd

theorem native_hofer_true_round_radius_sq_controls_product_dist (x c : P) (r : ℝ)
    (hr : 0≤r) (h : nativeHoferRadiusSq (x-c)≤r^2) : dist x c≤r := by
  rw [dist_eq_norm]
  change max |x.1-c.1| |x.2-c.2|≤r
  change (x.1-c.1)^2+(x.2-c.2)^2≤r^2 at h
  refine max_le ?_ ?_
  · apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs]
    linarith [sq_nonneg (x.2-c.2)]
  · apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs]
    linarith [sq_nonneg (x.1-c.1)]

theorem native_hofer_positive_C0_limit_at_true_center_gives_fixed_round_inner_circle
    (w : ℕ→P→ℝ) (u : P→ℝ) {U : Set P} (hU : IsOpen U) (hu : ContinuousOn u U)
    (hLim : TendstoUniformlyOn w u atTop U)
    (c : P) (hc : c∈U) (hPos : 0<u c) (R : ℝ) (hR : 0<R) :
    ∃ ℓ>0,ℓ<R ∧ ∃ m>0,
      {x : P|nativeHoferRadiusSq (x-c)=ℓ^2}⊆U ∧
      ∀ᶠ n in atTop,∀ x : P,nativeHoferRadiusSq (x-c)=ℓ^2→m≤w n x := by
  let m := u c/4
  have hm : 0<m := div_pos hPos (by norm_num)
  have hc' : 2*m<u c := by dsimp [m]; linarith
  have hC := (hu c hc).continuousAt (hU.mem_nhds hc)
  have hN : U∩{x : P|2*m<u x}∈𝓝 c :=
    inter_mem (hU.mem_nhds hc) (hC.preimage_mem_nhds (Ioi_mem_nhds hc'))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hN
  let ℓ := min (ε/2) (R/2)
  have hℓ : 0<ℓ := lt_min (half_pos hε) (half_pos hR)
  have hℓR : ℓ<R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hℓε : ℓ<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hCover (x : P) (hx : nativeHoferRadiusSq (x-c)=ℓ^2) : x∈U ∧ 2*m<u x :=
    hBall ((native_hofer_true_round_radius_sq_controls_product_dist x c ℓ hℓ.le hx.le).trans_lt hℓε)
  refine ⟨ℓ,hℓ,hℓR,m,hm,fun x hx=>(hCover x hx).1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim m hm] with n hn x hx
  have h := hn x (hCover x hx).1
  rw [Real.dist_eq,abs_lt] at h
  linarith [(hCover x hx).2,h.2]

#print axioms actual_native_bishop_same_Cayley_chart_C0_deficit_converges
#print axioms native_hofer_true_round_radius_sq_controls_product_dist
#print axioms native_hofer_positive_C0_limit_at_true_center_gives_fixed_round_inner_circle
end CannasHarness.Smooth.Ch11HoferNativeBoundary
