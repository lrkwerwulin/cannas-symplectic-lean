import CannasHarness.Chapter11HoferNativeBishopActualReflectedOriginPositiveSlope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}

theorem actual_reflected_same_native_original_origin_positive_slope_raw
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W),
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let T := fun n=>nativeCayleyDiskChart r (S.scale (m n)) (nativeCayleyRadialDir (S.center (m n)))
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let a := fun z=>(Q (g z)).1
      let u := fun z=>(Q (g z)).2
      let aN := fun n z=>F.height (m n+S.tail) (T n z)-(F.boundaryHeight (m n+S.tail)-A)
      let Slope := fun n=>fderiv ℝ (aN n) (0:P) domainS
      let Out := fun n=>nativeHoferOriginalOutwardHeightJet r (F.height (m n+S.tail)) (T n 0)
      StrictMono (fun n=>m n+S.tail) ∧
      ContMDiffOn IP IC 1 (fun z=>Q (g z)) (ball (0:P) (R/128)) ∧
      (∀ z∈closedBall (0:P) (R/128),z.1≤0→Q (g z)=((L.g z).1,L.v z)) ∧
      a 0=A ∧ u 0=ι B.c ∧ fderiv ℝ a (0:P) domainT=0 ∧
      fderiv ℝ a (0:P) domainS=Form.eval₁ α (u 0) (mfderiv IP IE u (0:P) domainT) ∧
      Tendsto Slope atTop (𝓝 (fderiv ℝ a (0:P) domainS)) ∧ Tendsto Out atTop atTop ∧
      ∃ η>0,η≤fderiv ℝ a (0:P) domainS ∧ ∀ᶠ n in atTop,
        T n 0∈nativeRoundBoundary r ∧ η≤Slope n ∧ η/S.scale (m n)≤Out n := by
  obtain ⟨R,hR,_,n₀,ψ,g,_Dg,_hG,hOrig,hN,hEq,hA,hU,_hCR,hT,_hS,hSigned,_hSplit,hTend,hOut,
    η,hη,hPos,hPre⟩ := B.actual_same_positive_depth_native_reflected_origin_outward_slope
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  exact ⟨R,hR,n₀,ψ,g,hOrig,hN,(fun z hz hzL=>hEq ⟨hz,hzL⟩),hA,hU,hT,hSigned,hTend,hOut,
    η,hη,hPos,hPre⟩

#print axioms actual_reflected_same_native_original_origin_positive_slope_raw
