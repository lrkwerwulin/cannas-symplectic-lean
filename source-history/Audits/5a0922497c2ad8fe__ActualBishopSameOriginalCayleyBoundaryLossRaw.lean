import CannasHarness.Chapter11HoferNativeSamePositiveDepthOriginalBoundaryLoss

/-! Independent literal audit: the actual complex pole, physical
Cayley map, original pullback measure, native horizontal jets,
and the order of the row, physical, and Cayley limits. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal

open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
theorem actual_original_real_pole_Cayley_window_raw
    {r ρ R : ℝ} (hr : 0<r) (hρ : 0<ρ) (hR : 0<R)
    {q : ℂ} (hq : ‖q‖=1) (hSmall : ρ/(2*r)*R<1) (z : P) (hz : z.1≤0) :
    let c := ρ/(2*r)
    let k := c*R
    let p := (q*(r:ℂ))*((((1+k)/(1-k)):ℝ):ℂ)
    let T := Complex.equivRealProdCLM
      ((q*(r:ℂ))*((1+(c:ℂ)*Complex.equivRealProdCLM.symm z)/(1-(c:ℂ)*Complex.equivRealProdCLM.symm z)))
    (nativeHoferExteriorClosedDiskPeak r p T-k^2)/(1-k^2)=R*(R-z.1)/((R-z.1)^2+z.2^2) := by
  rw [←native_hofer_cayley_harmonic_window_ratio]
  exact native_hofer_original_cayley_window_exact_pullback hr hρ hR hq hSmall z hz

theorem actual_same_original_source_circle_boundary_loss_raw
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O) (hK : IsCompact K) (hKO : K⊆O)
    (hd : 0<L.d) :
    ∃ R₀>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g₀ : P→W),
      ∃ ε>0,ε<R₀/128 ∧ ∃ η>0,
      let C := ∫ y in K,|nativeHoferPlaneExteriorDensity (Form.pullback ι α) y| ∂volume
      let a := fun z=>(B.originChart (g₀ z)).1
      let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      let H := fun z=>
        let ξ := reebProjection α X (L.v z) (mfderiv IP IE L.v z domainS)
        Form.eval₂ (Form.exteriorDerivative α) (L.v z) ξ (J (L.v z) ξ)
      let E₀ := ∫⁻ z in {z : P|z.1<0},ENNReal.ofReal (H z) ∂volume
      EqOn (fun z=>B.originChart (g₀ z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R₀/128)∩nativeBishopClosedCayleyLeft) ∧
      0<c₀ ∧ 2*ε*η≤c₀ ∧ ENNReal.ofReal c₀≤E₀ ∧ E₀≤ENNReal.ofReal C ∧
      ∃ (v : ℕ→ℕ) (D : StieltjesFunction ℝ) (p : P),
        let ν := Measure.map (nativeHoferCircle r) D.measure
        let k := fun n=>σ (L.τ (ψ (v n)+n₀))
        let ρ := fun n=>S.scale (k n)
        let u := fun n=>F.projection (k n+S.tail)
        let q := fun n=>nativeCayleyRadialDir (S.center (k n))
        let T := fun n=>nativeCayleyDiskChart r (ρ n) (q n)
        let μ := fun n=>
          let e := fun t : ℝ=>T n ((0,t):P)
          Measure.map e ((volume : Measure ℝ).withDensity fun t=>
            ENNReal.ofReal (Form.eval₁ α (u n (e t)) (mfderiv IR IE (u n∘e) t (1:ℝ))))
        let f := fun R n y=>
          let c := ρ n/(2*r)
          let w := c*R
          let pole := ((q n)*(r:ℂ))*((((1+w)/(1-w)):ℝ):ℂ)
          (nativeHoferExteriorClosedDiskPeak r pole y-w^2)/(1-w^2)
        let m := fun R : ℝ=>∫ z in {z : P|z.1<0},((R:ℂ)/((R:ℂ)-Complex.equivRealProdCLM.symm z)).re*H z
        let M := ν.real {p}
        let χ := fun δ x=>max 0 (1-dist x p/δ)
        StrictMono v ∧ StrictMono (fun n=>k n+S.tail) ∧ Tendsto ρ atTop (𝓝 0) ∧
        IsFiniteMeasure ν ∧ ν {x : P| ¬(x.1^2+x.2^2=r^2)}=0 ∧ ν univ≤ENNReal.ofReal C ∧
        (∀ f : P→ℝ,Continuous f→(∀ x,0≤f x)→(∀ x,f x≤1)→
          Tendsto (fun n=>∫ x,f x ∂(μ n)) atTop (𝓝 (∫ x,f x ∂ν))) ∧
        p.1^2+p.2^2=r^2 ∧ Tendsto (fun n=>T n 0) atTop (𝓝 p) ∧
        c₀≤M ∧ E₀≤ENNReal.ofReal M ∧ 0≤M-E₀.toReal ∧
        (∀ R>0,Tendsto (fun n=>∫ x,f R n x ∂(μ n)) atTop (𝓝 (m R))) ∧
        Tendsto m atTop (𝓝 E₀.toReal) ∧
        (∀ R>0,∀ δ>0,
          Tendsto (fun n=>∫ x,χ δ x*(1-f R n x) ∂(μ n)) atTop (𝓝 ((∫ x,χ δ x ∂ν)-m R))) ∧
        (∀ R : ℝ,Tendsto (fun δ=>(∫ x,χ δ x ∂ν)-m R) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (M-m R))) ∧
        Tendsto (fun R=>M-m R) atTop (𝓝 (M-E₀.toReal)) :=
  B.actual_same_positive_depth_halfplane_has_same_original_boundary_action_loss
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd

#print axioms actual_original_real_pole_Cayley_window_raw
#print axioms actual_same_original_source_circle_boundary_loss_raw
