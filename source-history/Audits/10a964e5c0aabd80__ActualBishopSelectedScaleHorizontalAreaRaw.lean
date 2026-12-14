import CannasHarness.Chapter11HoferNativeSamePositiveDepthMovingHorizontalScale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_original_moving_arc_horizontal_area_defect_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O) (n : ℕ) (b : P) {ρ : ℝ} (hρ : 0<ρ)
    {ε d ℓ : ℝ} (hε : 0≤ε) (hd : 0<d) (hℓ : 2≤ℓ) :
    let u := F.projection n
    let γ := fun t : ℝ=>nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b) ((0,t):P)
    let H := fun x=>
      let Xh := reebProjection α X (u x) (mfderiv IP IE u x domainS)
      Form.eval₂ (Form.exteriorDerivative α) (u x) Xh (J (u x) Xh)
    (d/(d+4*ε))^2*(∫ t in -ε..ε,Form.eval₁ α (u (γ t)) (mfderiv IR IE (u∘γ) t (1:ℝ)))≤
      (∫ x in ball (γ 0) (ℓ*(d*ρ))∩{y : P|y.1^2+y.2^2<r^2},H x)+
        (6/ℓ)*(∫ x in K,|nativeHoferPlaneExteriorDensity (Form.pullback ι α) x| ∂volume) :=
  actual_native_bishop_original_arc_controls_same_scale_horizontal_area
    F hr hα hX hJJ hPos hO hι hK hKO n b hρ hε hd hℓ

variable {V : Type*} [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IV" => 𝓘(ℝ,V)
variable {F : NativeFixedCharacteristicBishopFamily α X J r ι K} {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r (fun n=>
    nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}

theorem actual_same_selected_blowup_center_horizontal_area_raw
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
      let e := fun n (t : ℝ)=>nativeCayleyDiskChart r (ρ n)
        (nativeCayleyRadialDir (S.center (m n))) ((0,t):P)
      let u := fun n=>F.projection (m n+S.tail)
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let a := fun z=>(Q (g z)).1
      let c := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      StrictMono (fun n=>m n+S.tail) ∧ (∀ n,0<ρ n ∧ e n 0∈nativeRoundBoundary r) ∧
      Tendsto ρ atTop (𝓝 0) ∧ EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z))
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      Tendsto (fun n=>∫ t in -ε..ε,Form.eval₁ α (u n (e n t)) (mfderiv IR IE (u n∘e n) t (1:ℝ)))
        atTop (𝓝 c) ∧ 0<c ∧ 2*ε*η≤c ∧
      ∀ q<c,
        let d := 1+32*ε*c/(c-q)
        let ℓ := max 2 (24*(C+1)/(c-q))
        0<d ∧ 2≤ℓ ∧ Tendsto (fun n=>ℓ*(d*ρ n)) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,q<∫ x in ball (e n 0) (ℓ*(d*ρ n))∩{y : P | y.1^2+y.2^2<r^2},
          let Xh := reebProjection α X (u n x) (mfderiv IP IE (u n) x domainS)
          Form.eval₂ (Form.exteriorDerivative α) (u n x) Xh (J (u n x) Xh) :=
  B.actual_same_positive_depth_original_selected_scale_preserves_full_arc_threshold
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd

#print axioms actual_original_moving_arc_horizontal_area_defect_raw
#print axioms actual_same_selected_blowup_center_horizontal_area_raw

