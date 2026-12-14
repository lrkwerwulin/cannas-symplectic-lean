import CannasHarness.Chapter11HoferNativeBishopActualSingularHessianLayer

/-! Literal gate for the same original source, exact physical/Cayley
depths, and real iterated Fréchet derivative of the actual row. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 35000000
set_option synthInstance.maxHeartbeats 1750000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}

theorem true_original_depth_scale_threshold_when_actual_oscillation_is_small_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (n : ℕ) :
    let k := σ (L.τ n)
    let b := S.center k
    let ρ := S.scale k
    let T := nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)
    let d := (r-‖Complex.equivRealProdCLM.symm b‖)/ρ
    let z := nativeCayleyOriginalCenterPoint r ρ b
    let ℓ := -z.1
    let o := fun w=>(F.height (k+S.tail) (T w)-(F.boundaryHeight (k+S.tail)-A),
      j (F.projection (k+S.tail) (T w)))
    (∀ w∈closedBall z ℓ∩{w : P|w.1<0},‖o w-o z‖≤(1/64:ℝ)*ℓ)→
    ∃ w∈ball z ℓ∩{w : P|w.1<0},T w∈nativeHoferRoundDisk r ∧
      ℓ≤ -w.1 ∧ -w.1≤2*ℓ ∧ (1/128:ℝ)/d<‖fderiv ℝ (fderiv ℝ o) w‖ := by
  dsimp only
  intro hOsc
  let k := σ (L.τ n)
  let b := S.center k
  let ρ := S.scale k
  let T := nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b)
  let d := (r-‖Complex.equivRealProdCLM.symm b‖)/ρ
  let z := nativeCayleyOriginalCenterPoint r ρ b
  let ℓ := -z.1
  let o := fun w=>(F.height (k+S.tail) (T w)-(F.boundaryHeight (k+S.tail)-A),
    j (F.projection (k+S.tail) (T w)))
  rcases L.actual_original_depth_scale_Hessian_or_linear_observation_gain hr hj n with
    ⟨w,hw,_,_,hW⟩|⟨w,hw,hLow,hHigh,hW⟩
  · exact ((not_le_of_gt hW) (hOsc w hw)).elim
  · have hScalar : (1/128:ℝ)/d<‖iteratedFDeriv ℝ 2 o w‖ := hW
    rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hScalar
    exact ⟨w,hw,(native_cayley_cartesian_bijective_open hr (S.scale_pos k)
      (nativeCayleyRadialDir b) (native_cayley_radial_dir_unit b)).mapsTo hw.2,hLow,hHigh,hScalar⟩

variable [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V] [T2Space M] [CompactSpace M]

theorem true_same_characteristic_singular_original_second_derivative_layer_raw
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : L.d=0)
    {O : Set P} (hO : IsOpen O) (hK : IsCompact K) (hKO : K⊆O)
    (hι : ContMDiffOn IP IE ∞ ι O) (hFill : InjOn ι K) (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (c : P) (hc : c∈K) (hEc : ι c=L.v 0)
    (hSing : ∀ v : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c v)=0) :
    let k := fun n=>σ (L.τ n)
    let ρ := fun n=>S.scale (k n)
    let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (S.center (k n)))
    let z := fun n=>nativeCayleyOriginalCenterPoint r (ρ n) (S.center (k n))
    let obs := fun n w=>(F.height (k n+S.tail) (T n w)-(F.boundaryHeight (k n+S.tail)-A),
      j (F.projection (k n+S.tail) (T n w)))
    let h := fun n=>256*(sSup ((fun w=>dist (obs n w) (A,j (ι c))) ''
      (closedBall (0:P) 1∩{w : P|w.1≤0}))+1/(1+(n:ℝ)))
    (∀ n,0<h n) ∧ Tendsto h atTop (𝓝 0) ∧
    ∃ w : ℕ→P, (∀ n,(w n).1<0 ∧ T n (w n)∈nativeHoferRoundDisk r) ∧
      Tendsto w atTop (𝓝 (0:P)) ∧
      (∀ᶠ n in atTop,dist (w n) (z n)<h n ∧ -(z n).1≤ -(w n).1 ∧
        -(w n).1≤ -(z n).1+h n ∧ (1/64:ℝ)/h n<‖fderiv ℝ (fderiv ℝ (obs n)) (w n)‖) ∧
      Tendsto (fun n=>‖fderiv ℝ (fderiv ℝ (obs n)) (w n)‖) atTop atTop := by
  dsimp only
  obtain ⟨B⟩ := L.actual_zero_depth_singular_same_original_observed_Hessian_becomes_unbounded
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd hO hK hKO hι hFill hImm c hc hEc hSing
  let k := fun n=>σ (L.τ n)
  let ρ := fun n=>S.scale (k n)
  let b := S.center∘k
  let obs := L.actualMovingOriginalCayleyObservation
  have hNorm (n : ℕ) :
      ‖fderiv ℝ (fderiv ℝ (obs n)) (B.point n)‖=‖iteratedFDeriv ℝ 2 (obs n) (B.point n)‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
  refine ⟨B.length_pos,B.length_zero,B.point,?_,B.point_zero,?_,?_⟩
  · intro n
    exact ⟨B.point_strict n,(native_cayley_cartesian_bijective_open hr (S.scale_pos (k n))
      (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit _)).mapsTo (B.point_strict n)⟩
  · filter_upwards [B.layer_estimate] with n hn
    exact ⟨mem_ball.mp hn.1,hn.2.1,hn.2.2.1,(hNorm n).symm ▸ hn.2.2.2⟩
  · exact B.actual_Hessian_unbounded.congr (fun n=>(hNorm n).symm)

#print axioms true_original_depth_scale_threshold_when_actual_oscillation_is_small_raw
#print axioms true_same_characteristic_singular_original_second_derivative_layer_raw
