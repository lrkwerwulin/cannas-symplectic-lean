import CannasHarness.Chapter11HoferNativeSamePositiveDepthOriginalHorizontalThreshold

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}

theorem actual_same_disks_local_horizontal_atom_threshold_raw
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
      let C := ∫ q in K,|nativeHoferPlaneExteriorDensity (Form.pullback ι α) q| ∂volume
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let e := fun n (t : ℝ)=>nativeCayleyDiskChart r (S.scale (m n))
        (nativeCayleyRadialDir (S.center (m n))) ((0,t):P)
      let u := fun n=>F.projection (m n+S.tail)
      let μ := fun n=>Measure.map (e n) ((volume : Measure ℝ).withDensity fun t=>
        ENNReal.ofReal (Form.eval₁ α (u n (e n t)) (mfderiv IR IE (u n∘e n) t (1:ℝ))))
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let a := fun z=>(Q (g z)).1
      let m₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z))
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      0<m₀ ∧ 2*ε*η≤m₀ ∧
      ∃ (v : ℕ→ℕ) (ν : Measure P) (p : P),StrictMono v ∧
        StrictMono (fun n=>m (v n)+S.tail) ∧
        IsFiniteMeasure ν ∧ ν (nativeRoundBoundary r)ᶜ=0 ∧ ν univ≤ENNReal.ofReal C ∧
        (∀ f : P→ℝ,Continuous f→(∀ x,0≤f x)→(∀ x,f x≤1)→
          Tendsto (fun n=>∫ x,f x ∂(μ (v n))) atTop (𝓝 (∫ x,f x ∂ν))) ∧
        p∈nativeRoundBoundary r ∧ Tendsto (fun n=>e (v n) 0) atTop (𝓝 p) ∧
        m₀≤ν.real {p} ∧
        ∀ δ>0,∀ q<ν.real {p},∀ᶠ n in atTop,q<
          ∫ x in ball p δ∩{y : P | y.1^2+y.2^2<r^2},
           let Xh := reebProjection α X (u (v n) x) (mfderiv IP IE (u (v n)) x domainS)
           Form.eval₂ (Form.exteriorDerivative α) (u (v n) x) Xh (J (u (v n) x) Xh) :=
  B.actual_same_positive_depth_original_horizontal_area_preserves_full_seam_action_threshold
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd

#print axioms actual_same_disks_local_horizontal_atom_threshold_raw

