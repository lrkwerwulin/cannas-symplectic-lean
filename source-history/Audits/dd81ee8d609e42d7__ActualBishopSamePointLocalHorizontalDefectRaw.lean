import CannasHarness.Chapter11HoferNativeSameHalfPlaneOriginalAtomDefect

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 29000000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_original_primitive_exhaustion_image_shrinks_raw
    {r : ℝ} (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hScale : Tendsto ρ atTop (𝓝 0))
    (p : P) (hCenter : Tendsto (fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) 0)
      atTop (𝓝 p)) (R : ℕ) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n in atTop,
      nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) ''
        (closedBall (0:P) (R:ℝ)∩{z : P|z.1≤ -(1/((R:ℝ)+1))})
        ⊆ball p δ∩{y : P|y.1^2+y.2^2<r^2} :=
  native_hofer_cayley_exhaustion_images_shrink_to_same_original_center hr b ρ hρ hScale p hCenter R δ hδ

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

theorem actual_same_physical_original_point_ordered_weighted_horizontal_defect_raw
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
    ∃ R₀>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g₀ : P→W),
      ∃ ε>0,ε<R₀/128 ∧ ∃ η>0,
      let C := ∫ y in K,|nativeHoferPlaneExteriorDensity (Form.pullback ι α) y| ∂volume
      let Q := B.chart.chart.trans (nativeHoferTargetExit (E:=E) (ι B.c))
      let a := fun z=>(Q (g₀ z)).1
      let c := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      let H := fun (u : P→M) z=>
        let ξ := reebProjection α X (u z) (mfderiv IP IE u z domainS)
        Form.eval₂ (Form.exteriorDerivative α) (u z) ξ (J (u z) ξ)
      let W₀ := fun R : ℕ=>closedBall (0:P) (R:ℝ)∩{z : P|z.1≤ -(1/((R:ℝ)+1))}
      let I := fun R=>∫⁻ z in W₀ R,ENNReal.ofReal (H L.v z) ∂volume
      let E₀ := ∫⁻ z in {z : P | z.1<0},ENNReal.ofReal (H L.v z) ∂volume
      EqOn (fun z=>Q (g₀ z)) (fun z=>((L.g z).1,L.v z))
        (closedBall (0:P) (R₀/128)∩nativeBishopClosedCayleyLeft) ∧
      0<c ∧ 2*ε*η≤c ∧ ENNReal.ofReal c≤E₀ ∧ E₀≤ENNReal.ofReal C ∧
      ∃ (v : ℕ→ℕ) (D : StieltjesFunction ℝ) (p : P),
        let ν := Measure.map (nativeHoferCircle r) D.measure
        let k := fun n=>σ (L.τ (ψ (v n)+n₀))
        let ρ := fun n=>S.scale (k n)
        let u := fun n=>F.projection (k n+S.tail)
        let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (S.center (k n)))
        let μ := fun n=>
          let e := fun t : ℝ=>T n ((0,t):P)
          Measure.map e ((volume : Measure ℝ).withDensity fun t=>
            ENNReal.ofReal (Form.eval₁ α (u n (e t)) (mfderiv IR IE (u n∘e) t (1:ℝ))))
        let M := ν.real {p}
        StrictMono v ∧ StrictMono (fun n=>k n+S.tail) ∧ Tendsto ρ atTop (𝓝 0) ∧
        IsFiniteMeasure ν ∧ ν {x : P| ¬(x.1^2+x.2^2=r^2)}=0 ∧ ν univ≤ENNReal.ofReal C ∧
        (∀ f : P→ℝ,Continuous f→(∀ x,0≤f x)→(∀ x,f x≤1)→
          Tendsto (fun n=>∫ x,f x ∂(μ n)) atTop (𝓝 (∫ x,f x ∂ν))) ∧
        p.1^2+p.2^2=r^2 ∧ Tendsto (fun n=>T n 0) atTop (𝓝 p) ∧
        c≤M ∧ E₀≤ENNReal.ofReal M ∧ 0≤M-E₀.toReal ∧
        ∀ (f : P→ℝ),Continuous f→
          let q := fun R δ n=>∫ x in (ball p δ∩{y : P| y.1^2+y.2^2<r^2}) \ (T n '' W₀ R),
            f x*H (u n) x
          (∀ R,
            Tendsto (fun δ=>liminf (q R δ) atTop) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f p*(M-(I R).toReal))) ∧
            Tendsto (fun δ=>limsup (q R δ) atTop) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f p*(M-(I R).toReal)))) ∧
          Tendsto (fun R=>f p*(M-(I R).toReal)) atTop (𝓝 (f p*(M-E₀.toReal))) :=
  B.actual_same_positive_depth_halfplane_has_same_source_local_horizontal_defect_formula
    hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd

#print axioms actual_original_primitive_exhaustion_image_shrinks_raw
#print axioms actual_same_physical_original_point_ordered_weighted_horizontal_defect_raw

