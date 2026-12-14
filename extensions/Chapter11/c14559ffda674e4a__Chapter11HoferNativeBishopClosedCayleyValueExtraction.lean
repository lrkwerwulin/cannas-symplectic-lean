import CannasHarness.Chapter11HoferNativeBishopObservedClosedCayleyRows
import CannasHarness.Chapter11HoferNativeBishopFarAffineWholePlaneC0

/-! No target chart is needed to get one genuine continuous
observed limit on the entire closed left half-plane. The auxiliary
domain retraction is used only in the C⁰ diagonal, not for derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Filter Metric Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
open Ch11HoferNativeAscoli
local notation "P" => CylinderModel

def nativeBishopClosedCayleyRetract (z : P) : P := (-|z.1|,z.2)

theorem native_bishop_closed_cayley_retract_mem (z : P) :
    nativeBishopClosedCayleyRetract z∈nativeBishopClosedCayleyLeft := by
  change -|z.1|≤0
  exact neg_nonpos.mpr (abs_nonneg _)

theorem native_bishop_closed_cayley_retract_eq {z : P} (hz : z∈nativeBishopClosedCayleyLeft) :
    nativeBishopClosedCayleyRetract z=z := by
  change z.1≤0 at hz
  simp [nativeBishopClosedCayleyRetract,abs_of_nonpos hz]

theorem native_bishop_closed_cayley_retract_lipschitz : LipschitzWith 1 nativeBishopClosedCayleyRetract := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  change dist (nativeBishopClosedCayleyRetract x) (nativeBishopClosedCayleyRetract y)≤1*dist x y
  simp only [one_mul,dist_eq_norm]
  change ‖(-|x.1|-(-|y.1|),x.2-y.2)‖≤‖(x.1-y.1,x.2-y.2)‖
  rw [Prod.norm_mk,Prod.norm_mk]
  apply max_le_max _ le_rfl
  have he : -|x.1|-(-|y.1|)=-(|x.1|-|y.1|) := by ring
  rw [he,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- Compact ranges are required only separately on compact windows.
Each Ascoli choice refines the actual current strict index map, and
the checked abstract diagonal selects one sequence for them all. -/
theorem native_hofer_original_lipschitz_value_diagonal
    {Y : Type*} [MetricSpace Y] (f : ℕ→P→Y) (c : NNReal)
    (hLip : ∀ n,LipschitzWith c (f n))
    (hQ : ∀ L : ℝ,0≤L→∃ Q : Set Y,IsCompact Q ∧ ∀ n,MapsTo (f n) (closedBall (0:P) L) Q) :
    ∃ (τ : ℕ→ℕ) (g : P→Y),StrictMono τ ∧ LipschitzWith c g ∧
      (∀ L : ℝ,TendstoUniformlyOn (fun n=>f (τ n)) g atTop (closedBall (0:P) L)) ∧
      TendstoLocallyUniformly (fun n=>f (τ n)) g atTop := by
  classical
  have hFixed (s : ℕ→ℕ) (_hs : StrictMono s) (m : ℕ) :
      ∃ (t : ℕ→ℕ) (v : P→Y),StrictMono t ∧
        TendstoUniformlyOn (fun n=>f (s (t n))) v atTop (closedBall (0:P) ((m:ℝ)+1)) := by
    let L : ℝ := (m:ℝ)+1
    let B := closedBall (0:P) L
    obtain ⟨Q,hC,hM⟩ := hQ L (by positivity)
    let a := fun n (z : ↥B)=>f (s n) z.1
    have hL (n : ℕ) : LipschitzWith c (a n) := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro x y
      exact (lipschitzWith_iff_dist_le_mul.mp (hLip (s n))) x.1 y.1
    have hEqui : Equicontinuous a := by
      apply UniformEquicontinuous.equicontinuous
      apply Metric.uniformEquicontinuous_iff.mpr
      intro ε hε
      let b : ℝ := (c:ℝ)+1
      have hB : 0<b := by dsimp [b]; positivity
      refine ⟨ε/b,div_pos hε hB,?_⟩
      intro x y hxy n
      have hxy' := (lt_div_iff₀ hB).mp hxy
      have hD := (lipschitzWith_iff_dist_le_mul.mp (hL n)) x y
      exact hD.trans_lt (by dsimp [b] at hxy'; nlinarith [dist_nonneg (x:=x) (y:=y)])
    letI : CompactSpace ↥B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:P) L)
    obtain ⟨t,g,ht,_,hg⟩ := actual_metric_slice_ascoli_subsequence a
      (fun n=>(hL n).continuous) Q hC (fun n z=>hM (s n) z.2) hEqui
    let v : P→Y := fun z=>if hz : z∈B then g ⟨z,hz⟩ else f 0 z
    refine ⟨t,v,ht,?_⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hg ε hε] with n hn
    intro z hz
    rw [show v z=g ⟨z,hz⟩ from dif_pos hz]
    exact hn ⟨z,hz⟩
  obtain ⟨τ,g,hτ,hBall,hLoc⟩ := native_hofer_affine_C0_exhaustion_same_diagonal f hFixed
  refine ⟨τ,g,hτ,?_,hBall,hLoc⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have hP (z : P) := (hBall ‖z‖).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl : z∈closedBall (0:P) ‖z‖)
  exact le_of_tendsto' ((hP x).dist (hP y))
    (fun n=>(lipschitzWith_iff_dist_le_mul.mp (hLip (τ n))) x y)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

/-- The same original strict diagonal converges throughout the true closed
left half-plane and preserves its actual characteristic boundary trace.
The map on the auxiliary right half-plane is only a Lipschitz extension. -/
theorem actual_native_bishop_same_original_closed_cayley_C0_diagonal
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (j : M→V) (hj : ContMDiff IE IV ∞ j) (a₀ : ℝ)
    (hK : IsCompact K) (hι : ContinuousOn ι K)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (σ : ℕ→ℕ) (hσ : StrictMono σ) :
    let f := fun n=>nativeBishopSelectedCayleyObserved F j a₀ S.center S.scale (σ n+S.tail) (σ n)
    ∃ (τ : ℕ→ℕ) (g : P→ℝ×V),StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧
      LipschitzWith (8:NNReal) g ∧
      (∀ L : ℝ,TendstoUniformlyOn (fun n=>f (τ n)) g atTop
        (closedBall (0:P) L∩nativeBishopClosedCayleyLeft)) ∧
      (∀ z,(g z).2∈range j) ∧
      (∀ z : P,z.1=0→(g z).1=a₀ ∧ (g z).2∈(j∘ι) '' K) := by
  let f := fun n=>nativeBishopSelectedCayleyObserved F j a₀ S.center S.scale (σ n+S.tail) (σ n)
  let c := nativeBishopClosedCayleyRetract
  let a := fun n=>f n∘c
  have hRow (n : ℕ) := actual_native_bishop_selected_cayley_observation_closes_left_row F hr j hj a₀ S (σ n)
  have hL (n : ℕ) : LipschitzWith (8:NNReal) (a n) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    have h₁ := (lipschitzOnWith_iff_dist_le_mul.mp (hRow n).1)
      (c x) (native_bishop_closed_cayley_retract_mem x) (c y) (native_bishop_closed_cayley_retract_mem y)
    have h₂ : dist (c x) (c y)≤dist x y := by
      simpa only [NNReal.coe_one,one_mul] using
        (lipschitzWith_iff_dist_le_mul.mp native_bishop_closed_cayley_retract_lipschitz) x y
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h0 (n : ℕ) : (a n 0).1=a₀ := by
    have he : c 0=0 := native_bishop_closed_cayley_retract_eq (show (0:ℝ)≤0 from le_rfl)
    change (f n (c 0)).1=a₀
    rw [he]
    exact ((hRow n).2.2 0 rfl).1
  have href (n : ℕ) (z : P) : (a n z).2∈range j :=
    ⟨F.projection (σ n+S.tail) (nativeBishopSelectedDiskChart S.center S.scale r (σ n) (c z)),rfl⟩
  have hQ (L : ℝ) (_hL : 0≤L) :
      ∃ Q : Set (ℝ×V),IsCompact Q ∧ ∀ n,MapsTo (a n) (closedBall (0:P) L) Q := by
    refine ⟨Icc (a₀-8*L) (a₀+8*L) ×ˢ range j,
      isCompact_Icc.prod (isCompact_range hj.continuous),?_⟩
    intro n z hz
    have hd := (lipschitzWith_iff_dist_le_mul.mp (hL n)) z 0
    have hh := norm_fst_le (a n z-a n 0)
    change ‖(a n z).1-(a n 0).1‖≤‖a n z-a n 0‖ at hh
    rw [h0] at hh
    have h : |(a n z).1-a₀|≤8*L := by
      rw [← Real.norm_eq_abs]
      exact hh.trans ((by simpa only [dist_eq_norm,NNReal.coe_ofNat] using hd :
        ‖a n z-a n 0‖≤(8:ℝ)*dist z 0).trans (mul_le_mul_of_nonneg_left hz (by norm_num)))
    have h' := abs_le.mp h
    exact ⟨⟨by linarith [h'.1],by linarith [h'.2]⟩,href n z⟩
  obtain ⟨τ,g,hτ,hg,hBall,_⟩ := native_hofer_original_lipschitz_value_diagonal a 8 hL hQ
  have hPt (z : P) : Tendsto (fun n=>a (τ n) z) atTop (𝓝 (g z)) :=
    (hBall ‖z‖).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl)
  have hLeft (L : ℝ) : TendstoUniformlyOn (fun n=>f (τ n)) g atTop
      (closedBall (0:P) L∩nativeBishopClosedCayleyLeft) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hBall L) ε hε] with n hn
    intro z hz
    have he : a (τ n) z=f (τ n) z := congrArg (f (τ n)) (native_bishop_closed_cayley_retract_eq hz.2)
    exact he ▸ hn z hz.1
  have hComp : IsCompact ((j∘ι) '' K) := hK.image_of_continuousOn
    (hj.continuous.comp_continuousOn hι)
  refine ⟨τ,g,hτ,fun _ _ h=>Nat.add_lt_add_right (hσ (hτ h)) _,hg,hLeft,?_,?_⟩
  · intro z
    exact (isCompact_range hj.continuous).isClosed.mem_of_tendsto
      ((continuous_snd.tendsto (g z)).comp (hPt z)) (Eventually.of_forall fun n=>href (τ n) z)
  · intro z hz
    have hcz : c z=z := native_bishop_closed_cayley_retract_eq (show z.1≤0 from hz.le)
    have ht (n : ℕ) : (a (τ n) z).1=a₀ ∧ (a (τ n) z).2∈(j∘ι) '' K := by
      change (f (τ n) (c z)).1=a₀ ∧ (f (τ n) (c z)).2∈(j∘ι) '' K
      rw [hcz]
      exact (hRow (τ n)).2.2 z hz
    have h1 := (continuous_fst.tendsto (g z)).comp (hPt z)
    have he : (fun n=>(a (τ n) z).1)=fun _ : ℕ=>a₀ := funext fun n=>(ht n).1
    change Tendsto (fun n=>(a (τ n) z).1) atTop (𝓝 (g z).1) at h1
    rw [he] at h1
    exact ⟨tendsto_nhds_unique h1 tendsto_const_nhds,hComp.isClosed.mem_of_tendsto
      ((continuous_snd.tendsto (g z)).comp (hPt z)) (Eventually.of_forall fun n=>(ht n).2)⟩

#print axioms native_bishop_closed_cayley_retract_lipschitz
#print axioms native_hofer_original_lipschitz_value_diagonal
#print axioms actual_native_bishop_same_original_closed_cayley_C0_diagonal
end CannasHarness.Smooth.Ch11HoferNativeBubble

