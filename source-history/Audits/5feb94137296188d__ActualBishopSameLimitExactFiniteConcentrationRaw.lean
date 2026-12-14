import CannasHarness.Chapter11HoferNativeSameLimitExactFiniteConcentration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal BigOperators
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

theorem actual_original_horizontal_concentration_exact_weak_circle_singleton_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O)
    (m : ℕ→ℕ) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (ν : Measure P) [IsFiniteMeasure ν] (hSupp : ν {x : P | ¬ (x.1^2+x.2^2=r^2)}=0)
    (hWeak :
      let e := fun n (t : ℝ)=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) ((0,t):P)
      let u := fun n=>F.projection (m n)
      let μ := fun n=>Measure.map (e n) ((volume : Measure ℝ).withDensity fun t=>
        ENNReal.ofReal (Form.eval₁ α (u n (e n t)) (mfderiv IR IE (u n∘e n) t (1:ℝ))))
      ∀ f : P→ℝ,Continuous f→(∀ x,0≤f x)→(∀ x,f x≤1)→
        Tendsto (fun n=>∫ x,f x ∂(μ n)) atTop (𝓝 (∫ x,f x ∂ν)))
    (p : P) (hp : p.1^2+p.2^2=r^2) (s : ℝ) :
    (∀ δ>0,∀ q<s,∀ᶠ n in atTop,q<∫ x in ball p δ∩{y : P | y.1^2+y.2^2<r^2},
      let u := F.projection (m n)
      let ξ := reebProjection α X (u x) (mfderiv IP IE u x domainS)
      Form.eval₂ (Form.exteriorDerivative α) (u x) ξ (J (u x) ξ)) ↔ s≤ν.real {p} :=
  actual_native_bishop_original_horizontal_concentration_threshold_iff_true_circle_atom
    F hr hα hX hJJ hPos hO hι hK hKO m b ρ hρ ν hSupp hWeak p hp s

variable {V : Type*} [FiniteDimensional ℝ E] [Nontrivial E] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IV" => 𝓘(ℝ,V)
variable {F : NativeFixedCharacteristicBishopFamily α X J r ι K} {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r (fun n=>
    nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}

theorem actual_same_strict_left_limit_finite_quantitative_circle_concentration_raw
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
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let a := fun z=>(Q (g z)).1
      let c := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      let D₀ := {z : P | z.1<0}
      let H := fun u z=>
        let ξ := reebProjection α X (u z) (mfderiv IP IE u z domainS)
        Form.eval₂ (Form.exteriorDerivative α) (u z) ξ (J (u z) ξ)
      let M₀ := ∫⁻ z in D₀,ENNReal.ofReal (H L.v z) ∂volume
      EqOn (fun z=>Q (g z)) (fun z=>((L.g z).1,L.v z))
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      0<c ∧ 2*ε*η≤c ∧ ENNReal.ofReal c≤M₀ ∧ M₀≤ENNReal.ofReal C ∧
      ∃ (v : ℕ→ℕ) (D : StieltjesFunction ℝ) (p : P),
        let ν := Measure.map (nativeHoferCircle r) D.measure
        let u := fun n=>F.projection (m (v n)+S.tail)
        let μ := fun n=>Measure.map (e (v n)) ((volume : Measure ℝ).withDensity fun t=>
          ENNReal.ofReal (Form.eval₁ α (u n (e (v n) t))
            (mfderiv IR IE (u n∘e (v n)) t (1:ℝ))))
        let loc := fun x δ n=>∫ y in ball x δ∩{z : P | z.1^2+z.2^2<r^2},H (u n) y
        let Conc := fun x s=>∀ δ>0,∀ q<s,∀ᶠ n in atTop,q<loc x δ n
        StrictMono v ∧ StrictMono (fun n=>m (v n)+S.tail) ∧ Tendsto (ρ∘v) atTop (𝓝 0) ∧
        IsFiniteMeasure ν ∧ ν {x : P | ¬ (x.1^2+x.2^2=r^2)}=0 ∧ ν univ≤ENNReal.ofReal C ∧
        (∀ f : P→ℝ,Continuous f→(∀ x,0≤f x)→(∀ x,f x≤1)→
          Tendsto (fun n=>∫ x,f x ∂(μ n)) atTop (𝓝 (∫ x,f x ∂ν))) ∧
        p.1^2+p.2^2=r^2 ∧ Tendsto (fun n=>e (v n) 0) atTop (𝓝 p) ∧
        Tendsto (fun n=>∫ t in -ε..ε,Form.eval₁ α (u n (e (v n) t))
            (mfderiv IR IE (u n∘e (v n)) t (1:ℝ))) atTop (𝓝 c) ∧
        c≤ν.real {p} ∧ Conc p c ∧
        (∀ (x : P),x.1^2+x.2^2=r^2→∀ s : ℝ,Conc x s↔s≤ν.real {x}) ∧
        (∀ T : Finset P,(T:Set P)⊆{x : P | x.1^2+x.2^2=r^2}→∀ s : P→ℝ,
          (∀ x∈T,Conc x (s x))→(∑ x∈T,s x)≤C) ∧
        (∀ s>0,∃ T : Finset P,(T:Set P)={x : P | x.1^2+x.2^2=r^2 ∧ Conc x s} ∧
          T.card≤⌊C/s⌋₊) :=
  B.actual_same_positive_depth_limit_has_exact_finite_original_concentration_budget
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd

#print axioms actual_original_horizontal_concentration_exact_weak_circle_singleton_raw
#print axioms actual_same_strict_left_limit_finite_quantitative_circle_concentration_raw

