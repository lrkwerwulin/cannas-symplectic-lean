import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthActualWeakBoundaryAtom

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
noncomputable section
open Set Filter Function Manifold Metric Topology MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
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

theorem actual_weak_measure_original_source_circle_atom_raw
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
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W),∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let e := fun n (t : ℝ)=>nativeCayleyDiskChart r (S.scale (m n))
        (nativeCayleyRadialDir (S.center (m n))) ((0,t):P)
      let u := fun n=>F.projection (m n+S.tail)
      let μ := fun n=>Measure.map (e n) ((volume : Measure ℝ).withDensity fun t=>
        ENNReal.ofReal (Form.eval₁ α (u n (e n t)) (mfderiv IR IE (u n∘e n) t (1:ℝ))))
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let a := fun z=>(Q (g z)).1
      let mass := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      StrictMono (fun n=>m n+S.tail) ∧
      EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z))
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      0<2*ε*η ∧ 2*ε*η≤mass ∧
      (∀ n,IsFiniteMeasure (μ n) ∧ μ n (nativeRoundBoundary r)ᶜ=0 ∧
        (∀ p : P,μ n {p}=0)) ∧
      (∀ (s : ℕ→ℕ),StrictMono s→∀ ν : Measure P,IsFiniteMeasure ν→
        (∀ f : P→ℝ,Continuous f→(∀ x,0≤f x)→(∀ x,f x≤1)→
          Tendsto (fun n=>∫ x,f x ∂(μ (s n))) atTop (𝓝 (∫ x,f x ∂ν)))→
        (∀ p : P,Tendsto (fun n=>e (s n) 0) atTop (𝓝 p)→
          p∈nativeRoundBoundary r ∧ ENNReal.ofReal mass≤ν {p} ∧ 0<ν {p}) ∧
        ∃ p∈nativeRoundBoundary r,∃ v : ℕ→ℕ,StrictMono v ∧
          Tendsto (fun n=>e (s (v n)) 0) atTop (𝓝 p) ∧ ENNReal.ofReal mass≤ν {p} ∧ 0<ν {p}) := by
  obtain ⟨R,hR,n₀,ψ,g,_Dg,ε,hε,hεR,η,hη,_hG,hOrig,hExact,hLim,hM,hAt⟩ :=
    B.actual_same_positive_depth_weak_original_boundary_action_has_atom
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hd
  exact ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hOrig,hExact,by positivity,hLim,hM,hAt⟩

#print axioms actual_weak_measure_original_source_circle_atom_raw

