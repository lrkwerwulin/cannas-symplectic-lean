import CannasHarness.Chapter11HoferNativeBishopSameLimitHorizontalSeamAction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "cx" => Complex.equivRealProdCLM.symm

theorem actual_original_physical_window_contained_in_true_fixed_cayley_image_raw
    {r ρ w δ : ℝ} (hr : 0<r) (hρ : 0<ρ) (hw : 0≤w) (hSmall : w*ρ≤r/4)
    (q : ℂ) (hq : ‖q‖=1) :
    let T := nativeCayleyDiskChart r ρ q
    (ball (T 0) (w*ρ)∩{x : P | x.1^2+x.2^2<r^2})∩{y | δ*ρ≤r-‖cx y‖}
      ⊆T '' (closedBall (0:P) (4*w)∩{z : P | z.1≤ -δ/2}) :=
  native_hofer_cayley_inward_original_window_subset_fixed_image hr hρ hw hSmall q hq

theorem actual_original_cayley_determinant_upper_raw
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q : ℂ} (hq : ‖q‖=1)
    (z : P) (hz : z.1≤0) :
    0<(fderiv ℝ (nativeCayleyDiskChart r ρ q) z).det ∧
    (fderiv ℝ (nativeCayleyDiskChart r ρ q) z).det≤ρ^2 := by
  rw [(native_cayley_chart_actual_jacobian hr hρ hq z hz).1]
  exact native_hofer_cayley_actual_jacobian_le_original_scale_squared hr hρ hq z hz

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K} {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r (fun n=>
    nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}

theorem actual_same_strict_left_limit_horizontal_area_from_original_arc_raw
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O) (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W),
      ∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let C := ∫ y in K,|nativeHoferPlaneExteriorDensity (Form.pullback ι α) y| ∂volume
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let ρ := fun n=>S.scale (m n)
      let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (S.center (m n)))
      let e := fun n (t : ℝ)=>T n ((0,t):P)
      let u := fun n=>F.projection (m n+S.tail)
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let a := fun z=>(Q (g z)).1
      let c := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      let H := fun z=>
        let ξ := reebProjection α X (L.v z) (mfderiv IP IE L.v z domainS)
        Form.eval₂ (Form.exteriorDerivative α) (L.v z) ξ (J (L.v z) ξ)
      let U₀ := {z : P | z.1<0}
      let Mass := ∫⁻ z in U₀,ENNReal.ofReal (H z) ∂volume
      let Hn := fun n z=>
        let uRow := u n∘T n
        let aRow := fun x=>F.height (m n+S.tail) (T n x)-(F.boundaryHeight (m n+S.tail)-A)
        actualHoferDensity α uRow aRow (fun _=>1) z
      StrictMono (fun n=>m n+S.tail) ∧ Tendsto ρ atTop (𝓝 0) ∧
      EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z))
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      Tendsto (fun n=>∫ t in -ε..ε,Form.eval₁ α (u n (e n t)) (mfderiv IR IE (u n∘e n) t (1:ℝ)))
        atTop (𝓝 c) ∧ 0<c ∧ 2*ε*η≤c ∧ ENNReal.ofReal c≤Mass ∧ Mass≤ENNReal.ofReal C ∧
      ∀ q<c,∃ w>0,∃ δ>0,
        let S₀ := closedBall (0:P) (4*w)∩{z : P | z.1≤ -δ/2}
        IsCompact S₀ ∧ S₀⊆U₀ ∧
        Tendsto (fun n=>∫⁻ z in S₀,ENNReal.ofReal (Hn n z) ∂volume)
          atTop (𝓝 (∫⁻ z in S₀,ENNReal.ofReal (H z) ∂volume)) ∧
        ENNReal.ofReal q≤∫⁻ z in S₀,ENNReal.ofReal (H z) ∂volume :=
  B.actual_same_positive_depth_original_strict_left_limit_horizontal_area_ge_seam_action
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd

#print axioms actual_original_physical_window_contained_in_true_fixed_cayley_image_raw
#print axioms actual_original_cayley_determinant_upper_raw
#print axioms actual_same_strict_left_limit_horizontal_area_from_original_arc_raw

