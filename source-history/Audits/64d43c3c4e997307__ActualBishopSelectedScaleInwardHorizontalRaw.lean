import CannasHarness.Chapter11HoferNativeSamePositiveDepthInwardHorizontalWindow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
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

theorem actual_product_volume_near_original_circle_radial_shallow_raw
    {r w δ : ℝ} (hr : 0<r) (hwR : w≤r/4) (hδ : 0≤δ)
    {p : P} (hp : p.1^2+p.2^2=r^2) :
    (volume : Measure P) ((ball p w∩{y : P | y.1^2+y.2^2<r^2})∩{y | r-‖cx y‖<δ})
      ≤ENNReal.ofReal (16*w*δ) :=
  native_hofer_original_near_shallow_volume_le hr hwR hδ hp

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

omit [Nontrivial E] [FiniteDimensional ℝ V] in
theorem actual_selected_disks_original_horizontal_density_scale_cap_raw
    (S₀ : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hj : ContMDiff IE IV ∞ j) (hInj : ∀ p,Injective (mfderiv IE IV j p)) :
    ∃ B≥0,∀ n,∀ x : P,x.1^2+x.2^2≤r^2→
      let u := F.projection (n+S₀.tail)
      let ξ := reebProjection α X (u x) (mfderiv IP IE u x domainS)
      |Form.eval₂ (Form.exteriorDerivative α) (u x) ξ (J (u x) ξ)|≤B/(S₀.scale n)^2 :=
  actual_native_bishop_same_selected_original_horizontal_density_scale_cap F hα hX hJ hJs hj hInj S₀

theorem actual_same_selected_disks_positive_scaled_original_radial_depth_raw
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
      let H := fun n x=>
        let ξ := reebProjection α X (u n x) (mfderiv IP IE (u n) x domainS)
        Form.eval₂ (Form.exteriorDerivative α) (u n x) ξ (J (u n x) ξ)
      StrictMono (fun n=>m n+S.tail) ∧ (∀ n,0<ρ n ∧ e n 0∈nativeRoundBoundary r) ∧
      Tendsto ρ atTop (𝓝 0) ∧ EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z))
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      Tendsto (fun n=>∫ t in -ε..ε,Form.eval₁ α (u n (e n t)) (mfderiv IR IE (u n∘e n) t (1:ℝ)))
        atTop (𝓝 c) ∧ 0<c ∧ 2*ε*η≤c ∧
      ∃ Bcap≥0,(∀ n,∀ y : P,y.1^2+y.2^2≤r^2→|H n y|≤Bcap/(ρ n)^2) ∧
      ∀ q<c,
        let mid := (q+c)/2
        let d := 1+32*ε*c/(c-mid)
        let ℓ := max 2 (24*(C+1)/(c-mid))
        let w := ℓ*d
        let δ := min 1 ((c-q)/(64*w*(Bcap+1)))
        0<w ∧ 0<δ ∧ Tendsto (fun n=>w*ρ n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,q<∫ x in (ball (e n 0) (w*ρ n)∩{y : P | y.1^2+y.2^2<r^2})∩
          {y | δ*ρ n≤r-‖cx y‖},H n x :=
  B.actual_same_positive_depth_original_inward_selected_scale_preserves_arc_threshold
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd

#print axioms actual_product_volume_near_original_circle_radial_shallow_raw
#print axioms actual_selected_disks_original_horizontal_density_scale_cap_raw
#print axioms actual_same_selected_disks_positive_scaled_original_radial_depth_raw

